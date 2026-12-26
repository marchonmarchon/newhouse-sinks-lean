import CantorRefinement

/-! A finite-stage thickness argument using the smaller gap, not a
monotone ordering of gap widths. It applies to arbitrary finite branching. -/
namespace RankedBridges
open Set NewhouseGap

structure Witness (K : Frame) (stage : ℕ → Set ℝ) (g : Gap K) where
  rank : ℕ
  l : ℝ
  r : ℝ
  left_bound : K.lo ≤ l
  right_bound : r ≤ K.hi
  left_in : Icc l g.left ⊆ stage rank
  right_in : Icc g.right r ⊆ stage rank
  removed : ∀ x ∈ Ioo g.left g.right, x ∉ stage rank

/-- If a gap is absent from a stage, no bridge contained in that stage
can overlap its interior. This remains true when gap sizes reverse. -/
theorem left_clear {K : Frame} {stage : ℕ → Set ℝ}
    (nested : ∀ {i j : ℕ}, i ≤ j → stage j ⊆ stage i)
    {g h : Gap K} (G : Witness K stage g) (H : Witness K stage h)
    (hrank : G.rank ≤ H.rank) (ho : g.right ≤ h.left) : g.right ≤ H.l := by
  by_contra! hh
  let x := (max g.left H.l + g.right)/2
  have hm : max g.left H.l < g.right := max_lt_iff.mpr ⟨g.lt,hh⟩
  have h₁ : max g.left H.l < x := by dsimp [x]; linarith
  have h₂ : x < g.right := by dsimp [x]; linarith
  have hs : x ∈ stage H.rank := H.left_in
    ⟨(le_max_right _ _).trans h₁.le,h₂.le.trans ho⟩
  exact G.removed x ⟨(le_max_left _ _).trans_lt h₁,h₂⟩ (nested hrank hs)

theorem right_clear {K : Frame} {stage : ℕ → Set ℝ}
    (nested : ∀ {i j : ℕ}, i ≤ j → stage j ⊆ stage i)
    {g h : Gap K} (G : Witness K stage g) (H : Witness K stage h)
    (hrank : H.rank ≤ G.rank) (ho : g.right ≤ h.left) : G.r ≤ h.left := by
  by_contra! hh
  let x := (h.left + min h.right G.r)/2
  have hm : h.left < min h.right G.r := lt_min_iff.mpr ⟨h.lt,hh⟩
  have h₁ : h.left < x := by dsimp [x]; linarith
  have h₂ : x < min h.right G.r := by dsimp [x]; linarith
  have hs : x ∈ stage G.rank := G.right_in
    ⟨ho.trans h₁.le,h₂.le.trans (min_le_right _ _)⟩
  exact H.removed x ⟨h₁,h₂.trans_le (min_le_left _ _)⟩ (nested hrank hs)

/-- Every gap has two adjacent retained intervals. A uniform lower bound
on their length relative to that gap suffices for classical thickness.
No restriction on widths of descendants is needed. -/
theorem thick_of_ranked {K : Frame} {stage : ℕ → Set ℝ}
    (nested : ∀ {i j : ℕ}, i ≤ j → stage j ⊆ stage i)
    (τ : ℝ) (ht : 0 ≤ τ)
    (bridges : ∀ g : Gap K, ∃ W : Witness K stage g,
      τ*g.width ≤ g.left-W.l ∧ τ*g.width ≤ W.r-g.right) : Thick K τ := by
  have pair_bound (g h : Gap K) (ho : g.right ≤ h.left) :
      τ*min g.width h.width ≤ h.left-g.right := by
    obtain ⟨G,hGl,hGr⟩ := bridges g
    obtain ⟨H,hHl,hHr⟩ := bridges h
    rcases le_total G.rank H.rank with hh | hh
    · have hc := left_clear nested G H hh ho
      have hw := mul_le_mul_of_nonneg_left (min_le_right g.width h.width) ht
      linarith
    · have hc := right_clear nested G H hh ho
      have hw := mul_le_mul_of_nonneg_left (min_le_left g.width h.width) ht
      linarith
  constructor
  · intro g
    obtain ⟨G,hGl,hGr⟩ := bridges g
    exact ⟨by linarith [G.left_bound],by linarith [G.right_bound]⟩
  · intro g h hw
    constructor
    · intro ho
      simpa only [min_eq_left hw] using pair_bound g h ho
    · intro ho
      simpa only [min_eq_right hw] using pair_bound h g ho

/-- In particular, this discharges the old generation-order assumption
in the original binary interval presentation. -/
theorem binary_thick (P : CantorRefinement.Presentation) (τ : ℝ) (ht : 0 ≤ τ)
    (hsize : ∀ n p (hp : p ∈ P.level n),
      τ*(P.splitGap n p hp).width ≤ (P.left n p).2-(P.left n p).1 ∧
      τ*(P.splitGap n p hp).width ≤ (P.right n p).2-(P.right n p).1) :
    Thick P.frame τ := by
  apply thick_of_ranked (stage := P.stage) (fun h => P.stage_nested h) τ ht
  intro g
  obtain ⟨n,p,hp,rfl⟩ := P.gap_generation g
  let l := P.left n p
  let r := P.right n p
  refine ⟨⟨n+1,l.1,r.2,?_,?_,?_,?_,?_⟩,hsize n p hp⟩
  · exact (P.frame.bounded (P.endpoints_limit (n+1) l (P.left_mem n p hp)).1).1
  · exact (P.frame.bounded (P.endpoints_limit (n+1) r (P.right_mem n p hp)).2).2
  · intro x hx
    exact (P.mem_stage _ _).mpr ⟨l,P.left_mem n p hp,hx⟩
  · intro x hx
    exact (P.mem_stage _ _).mpr ⟨r,P.right_mem n p hp,hx⟩
  · intro x hx
    exact P.removed n p hp x hx

end RankedBridges
