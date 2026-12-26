import CantorRefinement

/-! Descendant-local thickness estimates. Unlike generation ordering, these
allow a very small gap in one branch and a larger, later gap elsewhere.
The affine example is an independent construction; it is NOT the dynamical
Cantor set Ω_N constructed in Gonchenko–Turaev–Shilnikov (1993). -/
noncomputable section
namespace LocalThickness
open Set NewhouseGap CantorRefinement

abbrev Seg := CantorRefinement.Segment

def span (p : Seg) : ℝ := p.2 - p.1

theorem span_mono {p q : Seg} (hp : p.1 ≤ p.2)
    (h : box p ⊆ box q) : span p ≤ span q := by
  have ha := h (show p.1 ∈ box p from ⟨le_rfl,hp⟩)
  have hb := h (show p.2 ∈ box p from ⟨hp,le_rfl⟩)
  exact sub_le_sub hb.2 ha.1

variable (P : Presentation)

/-- A later interval lies in an actual ancestor, not merely in the union
of the earlier intervals. -/
theorem ancestor (n k : ℕ) (q : Seg) (hq : q ∈ P.level (n+k)) :
    ∃ p ∈ P.level n, box q ⊆ box p := by
  induction k generalizing q with
  | zero => exact ⟨q, by simpa using hq, Subset.rfl⟩
  | succ k ih =>
    obtain ⟨r,hr,hc⟩ := P.children (n+k) q hq
    obtain ⟨p,hp,hsub⟩ := ih r hr
    refine ⟨p,hp,?_⟩
    rcases hc with h | h
    · rw [h]; exact (P.children_bounds (n+k) r hr).1.trans hsub
    · rw [h]; exact (P.children_bounds (n+k) r hr).2.trans hsub

theorem ancestor_of_le {n m : ℕ} (hm : n ≤ m) (q : Seg) (hq : q ∈ P.level m) :
    ∃ p ∈ P.level n, box q ⊆ box p := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, m = n+k := ⟨m-n, by omega⟩
  exact (ancestor P) n k q (by simpa [← hk] using hq)

/-- A point in a removed open gap still belongs to the parent. -/
theorem gap_inside (n : ℕ) (p : Seg) (hp : p ∈ P.level n) {x : ℝ}
    (hx : x ∈ Ioo (P.splitGap n p hp).left (P.splitGap n p hp).right) :
    x ∈ box p := by
  have hl := P.nondegenerate (n+1) _ (P.left_mem n p hp)
  have hr := P.nondegenerate (n+1) _ (P.right_mem n p hp)
  have he₁ := P.left_end n p hp
  have he₂ := P.right_end n p hp
  change (P.left n p).2 < x ∧ x < (P.right n p).1 at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Only descendant gaps inside a child need be smaller than the gap
that created that child. No global ordering of gap sizes is needed. -/
def DescendantSmall : Prop :=
  ∀ n p (hp : p ∈ P.level n) c,
    (c = P.left n p ∨ c = P.right n p) →
    ∀ m q (hq : q ∈ P.level m), n < m → box q ⊆ box c →
      (P.splitGap m q hq).width < (P.splitGap n p hp).width

/-- A gap at least as large as the parent's gap cannot enter either child.
Earlier gaps are absent from the stage; later gaps are descendants if they
enter the child, and hence smaller. -/
theorem large_gap_avoids_child (hs : (DescendantSmall P))
    (n : ℕ) (p : Seg) (hp : p ∈ P.level n) (c : Seg)
    (hc : c = P.left n p ∨ c = P.right n p)
    (m : ℕ) (q : Seg) (hq : q ∈ P.level m)
    (hlarge : (P.splitGap n p hp).width ≤ (P.splitGap m q hq).width)
    {x : ℝ} (hx : x ∈ box c)
    (hxg : x ∈ Ioo (P.splitGap m q hq).left (P.splitGap m q hq).right) : False := by
  have hcm : c ∈ P.level (n+1) := by
    rcases hc with h | h
    · rw [h]; exact P.left_mem n p hp
    · rw [h]; exact P.right_mem n p hp
  by_cases hm : m ≤ n
  · have hstage : x ∈ P.stage (n+1) := (P.mem_stage _ _).mpr ⟨c,hcm,hx⟩
    exact P.removed m q hq x hxg (P.stage_nested (by omega) hstage)
  · obtain ⟨a,ha,hqa⟩ := (ancestor_of_le P) (show n+1 ≤ m by omega) q hq
    have hxa : x ∈ box a := hqa ((gap_inside P) m q hq hxg)
    have he : a = c := by
      by_contra hne
      rcases P.separated (n+1) a c ha hcm hne with h | h
      · exact (not_lt_of_ge (hx.1.trans hxa.2)) h
      · exact (not_lt_of_ge (hxa.1.trans hx.2)) h
    have hsub : box q ⊆ box c := by simpa [he] using hqa
    exact (not_lt_of_ge hlarge) (hs n p hp c hc m q hq (by omega) hsub)

/-- Local replacement for CantorRefinement.thick_of_subdivision. -/
theorem thick_of_descendants (τ : ℝ) (hs : (DescendantSmall P))
    (hsize : ∀ n p (hp : p ∈ P.level n),
      τ*(P.splitGap n p hp).width ≤ span (P.left n p) ∧
      τ*(P.splitGap n p hp).width ≤ span (P.right n p)) : Thick P.frame τ := by
  apply thick_of_bridges
  intro g
  obtain ⟨n,p,hp,rfl⟩ := P.gap_generation g
  let l := P.left n p
  let r := P.right n p
  have hl := P.frame.bounded (P.endpoints_limit (n+1) l (P.left_mem n p hp)).1
  have hr := P.frame.bounded (P.endpoints_limit (n+1) r (P.right_mem n p hp)).2
  refine ⟨l.1,r.2,hl.1,hr.2,(hsize n p hp).1,(hsize n p hp).2,?_,?_⟩
  · intro h hlarge ho
    obtain ⟨m,q,hq,rfl⟩ := P.gap_generation h
    by_contra! hx
    let g' := P.splitGap m q hq
    let x := (max g'.left l.1 + g'.right)/2
    have hm : max g'.left l.1 < g'.right := max_lt_iff.mpr ⟨g'.lt,hx⟩
    have ha : max g'.left l.1 < x := by dsimp [x]; linarith
    have hb : x < g'.right := by dsimp [x]; linarith
    have hin : x ∈ box l := ⟨(le_max_right _ _).trans ha.le,hb.le.trans ho⟩
    exact (large_gap_avoids_child P) hs n p hp l (Or.inl rfl) m q hq hlarge hin
      ⟨(le_max_left _ _).trans_lt ha,hb⟩
  · intro h hlarge ho
    obtain ⟨m,q,hq,rfl⟩ := P.gap_generation h
    by_contra! hx
    let g' := P.splitGap m q hq
    let x := (g'.left + min g'.right r.2)/2
    have hm : g'.left < min g'.right r.2 := lt_min_iff.mpr ⟨g'.lt,hx⟩
    have ha : g'.left < x := by dsimp [x]; linarith
    have hb : x < min g'.right r.2 := by dsimp [x]; linarith
    have hin : x ∈ box r := ⟨ho.trans ha.le,hb.le.trans (min_le_right _ _)⟩
    exact (large_gap_avoids_child P) hs n p hp r (Or.inr rfl) m q hq hlarge hin
      ⟨ha,hb.trans_le (min_le_left _ _)⟩

/-- Uniform *relative* bounds imply the local descendant condition. The
fraction u bounds all gaps from above; d bounds them from below; ρ bounds
child widths. It suffices that u ρ < d. -/
theorem descendant_small_of_ratios (u d ρ : ℝ) (hu : 0 ≤ u)
    (hstrict : u*ρ < d)
    (hgap : ∀ n p (hp : p ∈ P.level n),
      d*span p ≤ (P.splitGap n p hp).width ∧
      (P.splitGap n p hp).width ≤ u*span p)
    (hchild : ∀ n p (hp : p ∈ P.level n),
      span (P.left n p) ≤ ρ*span p ∧ span (P.right n p) ≤ ρ*span p) :
    (DescendantSmall P) := by
  intro n p hp c hc m q hq hnm hsub
  have hcp : span c ≤ ρ*span p := by
    rcases hc with h | h
    · rw [h]; exact (hchild n p hp).1
    · rw [h]; exact (hchild n p hp).2
  have hqcp := span_mono (P.nondegenerate m q hq).le hsub
  have hpositive : 0 < span p := sub_pos.mpr (P.nondegenerate n p hp)
  calc
    (P.splitGap m q hq).width ≤ u*span q := (hgap m q hq).2
    _ ≤ u*span c := mul_le_mul_of_nonneg_left hqcp hu
    _ ≤ u*(ρ*span p) := mul_le_mul_of_nonneg_left hcp hu
    _ = (u*ρ)*span p := by ring
    _ < d*span p := mul_lt_mul_of_pos_right hstrict hpositive
    _ ≤ (P.splitGap n p hp).width := (hgap n p hp).1

end LocalThickness

end
