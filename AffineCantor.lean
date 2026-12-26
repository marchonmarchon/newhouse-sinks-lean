import LocalThickness
import HolonomyThickness

/-! A concrete family of arbitrarily thick compact sets. This is a test
of the thickness interface, not an identification with the horseshoes of
an arbitrary homoclinic tangency. -/
noncomputable section
namespace AffineCantor
open Set NewhouseGap CantorRefinement LocalThickness

abbrev Seg := CantorRefinement.Segment

def left (r : ℝ) (p : Seg) : Seg := (p.1, p.1 + r * span p)
def right (r : ℝ) (p : Seg) : Seg := (p.2 - r * span p, p.2)

noncomputable def level (r : ℝ) : ℕ → Finset Seg
  | 0 => by classical exact {(0,1)}
  | n+1 => by classical exact (level r n).biUnion (fun p => {left r p,right r p})

theorem mem_succ (r : ℝ) (n : ℕ) (q : Seg) :
    q ∈ level r (n+1) ↔ ∃ p ∈ level r n, q = left r p ∨ q = right r p := by
  classical
  simp [level]

theorem left_span (r : ℝ) (p : Seg) : span (left r p) = r*span p := by
  simp [left,span] <;> ring

theorem right_span (r : ℝ) (p : Seg) : span (right r p) = r*span p := by
  simp [right,span] <;> ring

theorem middle_gap (r : ℝ) (p : Seg) :
    (right r p).1 - (left r p).2 = (1-2*r)*span p := by
  unfold left right span
  dsimp
  ring

theorem child_positive {r : ℝ} (hr : 0 < r) {p : Seg} (hp : p.1 < p.2) :
    (left r p).1 < (left r p).2 ∧ (right r p).1 < (right r p).2 := by
  have h : 0 < r*span p := mul_pos hr (sub_pos.mpr hp)
  constructor
  · have hL : 0 < span (left r p) := by rw [left_span]; exact h
    exact sub_pos.mp hL
  · have hR : 0 < span (right r p) := by rw [right_span]; exact h
    exact sub_pos.mp hR

theorem middle_positive {r : ℝ} (hr : r < 1/2) {p : Seg} (hp : p.1 < p.2) :
    (left r p).2 < (right r p).1 := by
  apply sub_pos.mp
  rw [middle_gap]
  exact mul_pos (by linarith) (sub_pos.mpr hp)

theorem child_bounds {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {p : Seg} (hp : p.1 < p.2) {q : Seg}
    (hq : q = left r p ∨ q = right r p) : p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
  have h := child_positive hr hp
  have hm := middle_positive hr' hp
  have he₁ : (left r p).1 = p.1 := rfl
  have he₂ : (right r p).2 = p.2 := rfl
  rcases hq with rfl | rfl
  · exact ⟨he₁.ge, by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], he₂.le⟩

theorem level_positive {r : ℝ} (hr : 0 < r) (n : ℕ) (p : Seg)
    (hp : p ∈ level r n) : p.1 < p.2 := by
  induction n generalizing p with
  | zero =>
    have he : p = ((0,1) : Seg) := by simpa [level] using hp
    rw [he]; norm_num
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := (mem_succ r n p).mp hp
    have h := child_positive hr (ih q hq)
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2

theorem level_separated {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (n : ℕ) (p q : Seg) (hp : p ∈ level r n) (hq : q ∈ level r n)
    (hne : p ≠ q) : p.2 < q.1 ∨ q.2 < p.1 := by
  induction n generalizing p q with
  | zero =>
    have ep : p = ((0,1) : Seg) := by simpa [level] using hp
    have eq : q = ((0,1) : Seg) := by simpa [level] using hq
    exact False.elim (hne (ep.trans eq.symm))
  | succ n ih =>
    obtain ⟨a,ha,ep⟩ := (mem_succ r n p).mp hp
    obtain ⟨b,hb,eq⟩ := (mem_succ r n q).mp hq
    have ha' := level_positive hr n a ha
    have hb' := level_positive hr n b hb
    by_cases he : a = b
    · subst b
      rcases ep with ep | ep <;> rcases eq with eq | eq
      · exact False.elim (hne (ep.trans eq.symm))
      · left; rw [ep,eq]; exact middle_positive hr' ha'
      · right; rw [ep,eq]; exact middle_positive hr' ha'
      · exact False.elim (hne (ep.trans eq.symm))
    · have hp' := child_bounds hr hr' ha' ep
      have hq' := child_bounds hr hr' hb' eq
      rcases ih a b ha hb he with h | h
      · exact Or.inl (hp'.2.trans_lt (h.trans_le hq'.1))
      · exact Or.inr (hq'.2.trans_lt (h.trans_le hp'.1))

noncomputable def presentation (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) : Presentation where
  root := (0,1)
  level := level r
  left := fun _ => left r
  right := fun _ => right r
  zero := by classical simp [level]
  nondegenerate := level_positive hr
  separated := level_separated hr hr'
  left_mem := fun n p hp => (mem_succ r n _).mpr ⟨p,hp,Or.inl rfl⟩
  right_mem := fun n p hp => (mem_succ r n _).mpr ⟨p,hp,Or.inr rfl⟩
  children := fun n q hq => (mem_succ r n q).mp hq
  left_end := fun _ _ _ => rfl
  right_end := fun _ _ _ => rfl
  middle := fun n p hp => middle_positive hr' (level_positive hr n p hp)

theorem split_width (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) (n : ℕ) (p : Seg)
    (hp : p ∈ (presentation r hr hr').level n) :
    ((presentation r hr hr').splitGap n p hp).width = (1-2*r)*span p :=
  middle_gap r p

/-- The standard two-branch affine construction has thickness at least
r/(1-2r), derived from the explicit construction. -/
theorem affine_thickness (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    Thick (presentation r hr hr').frame (r/(1-2*r)) := by
  let P := presentation r hr hr'
  have hd : 0 < 1-2*r := by linarith
  have hs : DescendantSmall P := by
    apply descendant_small_of_ratios P (1-2*r) (1-2*r) r hd.le
    · have hh : (1-2*r)*r < (1-2*r)*1 := mul_lt_mul_of_pos_left (by linarith) hd
      simpa using hh
    · intro n p hp
      have h := split_width r hr hr' n p hp
      exact ⟨h.ge,h.le⟩
    · intro n p hp
      exact ⟨(left_span r p).le,(right_span r p).le⟩
  apply thick_of_descendants P _ hs
  intro n p hp
  have h := split_width r hr hr' n p hp
  have hc : r/(1-2*r) * (1-2*r) = r := div_mul_cancel₀ r hd.ne'
  constructor
  · change r/(1-2*r) * (P.splitGap n p hp).width ≤ span (left r p)
    rw [h,left_span,← mul_assoc,hc]
  · change r/(1-2*r) * (P.splitGap n p hp).width ≤ span (right r p)
    rw [h,right_span,← mul_assoc,hc]

/-- An explicit parameter choice gives every positive thickness lower
bound, with hull [0,1] and a nonempty central complementary gap. -/
theorem arbitrary_thickness (T : ℝ) (hT : 0 < T) :
    ∃ K : Frame, K.lo = 0 ∧ K.hi = 1 ∧ Thick K T ∧ Nonempty (Gap K) := by
  let r := T/(2*T+1)
  have hD : 0 < 2*T+1 := by linarith
  have hr : 0 < r := div_pos hT hD
  have hr' : r < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hd : 0 < 1-2*r := by linarith
  have he : r/(1-2*r) = T := by
    apply (div_eq_iff hd.ne').mpr
    have h : r*(2*T+1) = T := div_mul_cancel₀ T hD.ne'
    nlinarith
  let P := presentation r hr hr'
  refine ⟨P.frame,rfl,rfl,?_,?_⟩
  · exact he ▸ affine_thickness r hr hr'
  · exact ⟨P.splitGap 0 P.root (by simp [P.zero])⟩

/-- Each stage of the affine construction has exactly one diameter. -/
theorem level_span (r : ℝ) (n : ℕ) (p : Seg) (hp : p ∈ level r n) :
    span p = r ^ n := by
  induction n generalizing p with
  | zero =>
    have he : p = ((0,1) : Seg) := by simpa [level] using hp
    simp [he,span]
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := (mem_succ r n p).mp hp
    rcases he with rfl | rfl
    · rw [left_span,ih q hq,pow_succ']
    · rw [right_span,ih q hq,pow_succ']

theorem affine_mesh (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    (presentation r hr hr').VanishingMesh := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show r < 1 by linarith)
  refine ⟨n,?_⟩
  intro p hp
  change span p < ε
  rwa [level_span r n p hp]

theorem affine_cantor (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    Perfect (presentation r hr hr').limitSet ∧
    IsNowhereDense (presentation r hr hr').limitSet :=
  ⟨(presentation r hr hr').perfect_of_mesh (affine_mesh r hr hr'),
   (presentation r hr hr').nowhere_dense_of_mesh (affine_mesh r hr hr')⟩

/-- The first removed gap witnesses sharpness of the thickness bound. -/
theorem affine_thickness_iff (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) (τ : ℝ) :
    Thick (presentation r hr hr').frame τ ↔ τ ≤ r / (1-2*r) := by
  constructor
  · intro ht
    let P := presentation r hr hr'
    let g := P.splitGap 0 P.root (by simp [P.zero])
    have hl := (ht.1 g).1
    change τ * ((1 - r*(1-0)) - (0 + r*(1-0))) ≤ 0 + r*(1-0) - 0 at hl
    exact (le_div_iff₀ (show 0 < 1-2*r by linarith)).mpr (by linarith only [hl])
  · exact (affine_thickness r hr hr').mono

/-- Full difference interval if and only if the contraction ratio is at
least one third. This includes equality for the middle-thirds Cantor set. -/
theorem full_difference_iff (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    {d | ∃ x ∈ (presentation r hr hr').limitSet,
      ∃ y ∈ (presentation r hr hr').limitSet, x - y = d} = Icc (-1 : ℝ) 1 ↔ 1/3 ≤ r := by
  let P := presentation r hr hr'
  constructor
  · intro hall
    by_contra! hsmall
    let g := P.splitGap 0 P.root (by simp [P.zero])
    have hside (x : ℝ) (hx : x ∈ P.limitSet) : x ≤ r ∨ 1-r ≤ x := by
      by_contra! h
      apply g.empty x hx
      change 0 + r*(1-0) < x ∧ x < 1 - r*(1-0)
      simpa using h
    have hd : (1-r)/2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [← hall] at hd
    obtain ⟨x,hx,y,hy,hxy⟩ := hd
    have hxl : x ≤ 1 := (P.frame.bounded hx).2
    have hyr : 0 ≤ y := (P.frame.bounded hy).1
    rcases hside x hx with hx' | hx'
    · linarith
    · rcases hside y hy with hy' | hy' <;> linarith
  · intro hlarge
    have ht : Thick P.frame 1 := (affine_thickness_iff r hr hr' 1).mpr
      ((le_div_iff₀ (show 0 < 1-2*r by linarith)).mpr (by linarith))
    have h := HolonomyThickness.self_difference P.frame ht
    change {d | ∃ x ∈ P.limitSet, ∃ y ∈ P.limitSet, x - y = d} =
      Icc (0-1 : ℝ) (1-0) at h
    simpa only [zero_sub,sub_zero] using h

theorem any_exact_thickness (T : ℝ) (hT : 0 < T) :
    ∃ K : Frame, K.lo = 0 ∧ K.hi = 1 ∧ Perfect K.carrier ∧
      IsNowhereDense K.carrier ∧ (∀ τ, Thick K τ ↔ τ ≤ T) := by
  let r := T/(2*T+1)
  have hD : 0 < 2*T+1 := by linarith
  have hr : 0 < r := div_pos hT hD
  have hr' : r < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hd : 0 < 1-2*r := by linarith
  have he : r/(1-2*r) = T := by
    apply (div_eq_iff hd.ne').mpr
    have h : r*(2*T+1) = T := div_mul_cancel₀ T hD.ne'
    linarith
  obtain ⟨hperf,hnw⟩ := affine_cantor r hr hr'
  refine ⟨(presentation r hr hr').frame,rfl,rfl,hperf,hnw,?_⟩
  intro τ
  rw [affine_thickness_iff r hr hr',he]

end AffineCantor

end
