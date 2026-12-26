import FlexCode

/-!
# Thickness for a distorted binary coding

A transversal is specified on one-sided binary itineraries. A common prefix
contracts its diameter and preserves order. A four-point estimate bounds the
relative distortion of the central gap and each bridge under any prefix.
The proofs construct all intervals of a binary refinement and identify its
limit set with the range of the coding. No branch map on the complementary
intervals is required.
-/
noncomputable section
namespace LinkedHorseshoe.Flex.Control
open Set Function Filter Topology NewhouseGap CantorRefinement
open DynamicalCantor (words mem_words split_last)

variable {ρ : ℝ} {L : Code → ℝ} (S : Control ρ L)
include S

theorem continuous : Continuous L := by
  refine continuous_iff_continuousAt.mpr fun s => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have h : ∀ᶠ t : Code in 𝓝 s, ∀ i : Fin n, t i = s i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun a : Code => a i.val) := continuous_apply _
    exact hc.continuousAt ((isOpen_discrete {s i.val}).mem_nhds (mem_singleton (s i.val)))
  filter_upwards [h] with t ht
  rw [Real.dist_eq]
  exact (S.shrink n t s (fun i hi => ht ⟨i,hi⟩)).trans_lt (by linarith)

theorem first_sep (s t : Code) : L (cons false s) < L (cons true t) := by
  rcases S.rate with h|h <;> linarith [(S.left s).2,(S.right t).1]

theorem ordered {s t : Code} (hs : s 0 = false) (ht : t 0 = true) : L s < L t := by
  have h := S.first_sep (tail s) (tail t)
  rwa [← hs,← ht,cons_tail,cons_tail] at h

theorem injective : Injective L := by
  intro s t he
  by_contra hne
  obtain ⟨w,u,v,rfl,rfl,huv⟩ := first_diff hne
  cases hu : u 0 <;> cases hv : v 0
  · exact huv (hu.trans hv.symm)
  · exact (S.order w u v (S.ordered hu hv)).ne he
  · exact (S.order w v u (S.ordered hv hu)).ne he.symm
  · exact huv (hu.trans hv.symm)

theorem lower (s : Code) : L zeros ≤ L s := by
  by_cases h : zeros = s
  · rw [h]
  obtain ⟨w,u,v,hu,hv,hne⟩ := first_diff h
  have h₀ : u 0 = false := (push_tail w u 0).symm.trans (by rw [← hu]; rfl)
  have h₁ : v 0 = true := by
    cases h' : v 0
    · exact False.elim (hne (h₀.trans h'.symm))
    · rfl
  rw [hu,hv]
  exact (S.order w u v (S.ordered h₀ h₁)).le

theorem upper (s : Code) : L s ≤ L ones := by
  by_cases h : s = ones
  · rw [h]
  obtain ⟨w,u,v,hu,hv,hne⟩ := first_diff h
  have h₁ : v 0 = true := (push_tail w v 0).symm.trans (by rw [← hv]; rfl)
  have h₀ : u 0 = false := by
    cases h' : u 0
    · rfl
    · exact False.elim (hne (h'.trans h₁.symm))
  rw [hu,hv]
  exact (S.order w u v (S.ordered h₀ h₁)).le

theorem weak (w : List Bool) {s t : Code} (h : L s ≤ L t) :
    L (push w s) ≤ L (push w t) := by
  rcases h.eq_or_lt with he|hl
  · rw [S.injective he]
  · exact (S.order w s t hl).le

def frame : Frame where
  carrier := range L
  compact := isCompact_range S.continuous
  lo := L zeros
  hi := L ones
  lo_mem := ⟨zeros,rfl⟩
  hi_mem := ⟨ones,rfl⟩
  bounded := by
    rintro _ ⟨s,rfl⟩
    exact ⟨S.lower s,S.upper s⟩

def cyl (_S : Control ρ L) (w : List Bool) : Segment :=
  (L (push w zeros),L (push w ones))

theorem cyl_pos (w : List Bool) : (S.cyl w).1 < (S.cyl w).2 :=
  S.order w _ _ (S.ordered (s := zeros) (t := ones) rfl rfl)

theorem cyl_sep (w v : List Bool) (hlen : w.length = v.length) (hne : w ≠ v) :
    (S.cyl w).2 < (S.cyl v).1 ∨ (S.cyl v).2 < (S.cyl w).1 := by
  induction w generalizing v with
  | nil => cases v with
    | nil => exact False.elim (hne rfl)
    | cons b v => simp at hlen
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      by_cases he : a = b
      · subst b
        have htail : w ≠ v := fun e => hne (by rw [e])
        have hlen' : w.length = v.length := by simpa using hlen
        rcases ih v hlen' htail with h | h
        · exact Or.inl (S.order [a] (push w ones) (push v zeros) h)
        · exact Or.inr (S.order [a] (push v ones) (push w zeros) h)
      · cases a <;> cases b
        · exact False.elim (he rfl)
        · exact Or.inl (S.first_sep (push w ones) (push v zeros))
        · exact Or.inr (S.first_sep (push v ones) (push w zeros))
        · exact False.elim (he rfl)

theorem cyl_inj (w v : List Bool) (hlen : w.length = v.length)
    (he : S.cyl w = S.cyl v) : w = v := by
  by_contra hne
  rcases S.cyl_sep w v hlen hne with h | h
  · rw [← he] at h
    exact (not_lt_of_ge (S.cyl_pos w).le) h
  · rw [he] at h
    exact (not_lt_of_ge (S.cyl_pos v).le) h

noncomputable def level (n : ℕ) : Finset Segment := by
  classical
  exact (words n).image S.cyl

theorem mem_level (n : ℕ) (p : Segment) : p ∈ S.level n ↔
    ∃ w : List Bool, w.length = n ∧ S.cyl w = p := by
  classical
  simp [level,Finset.mem_image,mem_words]

noncomputable def address (n : ℕ) (p : Segment) (hp : p ∈ S.level n) : List Bool :=
  Classical.choose ((S.mem_level n p).mp hp)

theorem address_length (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.address n p hp).length = n := (Classical.choose_spec ((S.mem_level n p).mp hp)).1

theorem address_cyl (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    S.cyl (S.address n p hp) = p := (Classical.choose_spec ((S.mem_level n p).mp hp)).2

theorem address_unique (n : ℕ) (p : Segment) (hp : p ∈ S.level n)
    (w : List Bool) (hw : w.length = n) (he : S.cyl w = p) :
    S.address n p hp = w :=
  S.cyl_inj _ _ ((S.address_length n p hp).trans hw.symm)
    ((S.address_cyl n p hp).trans he.symm)

noncomputable def child (n : ℕ) (p : Segment) (b : Bool) : Segment := by
  classical
  exact if h : p ∈ S.level n then S.cyl (S.address n p h ++ [b]) else p

theorem child_eq (n : ℕ) (p : Segment) (hp : p ∈ S.level n) (b : Bool) :
    S.child n p b = S.cyl (S.address n p hp ++ [b]) := by
  classical
  simp [child,hp]

theorem child_mem (n : ℕ) (p : Segment) (hp : p ∈ S.level n) (b : Bool) :
    S.child n p b ∈ S.level (n+1) := by
  rw [S.child_eq n p hp b]
  apply (S.mem_level (n+1) _).mpr
  exact ⟨S.address n p hp ++ [b],by simp [S.address_length n p hp],rfl⟩

theorem child_left (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.child n p false).1 = p.1 := by
  rw [S.child_eq n p hp false]
  simp only [cyl,push_append,push,cons_zeros]
  exact congrArg Prod.fst (S.address_cyl n p hp)

theorem child_right (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.child n p true).2 = p.2 := by
  rw [S.child_eq n p hp true]
  simp only [cyl,push_append,push,cons_ones]
  exact congrArg Prod.snd (S.address_cyl n p hp)

theorem child_middle (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.child n p false).2 < (S.child n p true).1 := by
  rw [S.child_eq n p hp false,S.child_eq n p hp true]
  simp only [cyl,push_append,push]
  exact S.order _ _ _ (S.first_sep _ _)

/-- Every finite prefix indexes one interval with endpoints given by
the two constant tails. -/
noncomputable def presentation : Presentation where
  root := (L zeros,L ones)
  level := S.level
  left := fun n p => S.child n p false
  right := fun n p => S.child n p true
  zero := by classical simp [level,words,cyl,push]
  nondegenerate := by
    intro n p hp
    obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
    exact S.cyl_pos w
  separated := by
    intro n p q hp hq hne
    obtain ⟨w,hw,rfl⟩ := (S.mem_level n p).mp hp
    obtain ⟨v,hv,rfl⟩ := (S.mem_level n q).mp hq
    exact S.cyl_sep w v (hw.trans hv.symm) (fun h => hne (congrArg S.cyl h))
  left_mem := fun n p hp => S.child_mem n p hp false
  right_mem := fun n p hp => S.child_mem n p hp true
  children := by
    intro n q hq
    obtain ⟨w,hw,rfl⟩ := (S.mem_level (n+1) q).mp hq
    have hne : w ≠ [] := by intro he; subst w; simp at hw
    obtain ⟨v,b,rfl⟩ := split_last w hne
    have hv : v.length = n := by simpa using hw
    have hp : S.cyl v ∈ S.level n := (S.mem_level n _).mpr ⟨v,hv,rfl⟩
    have he := S.address_unique n (S.cyl v) hp v hv rfl
    refine ⟨S.cyl v,hp,?_⟩
    cases b
    · left; rw [S.child_eq n _ hp false,he]
    · right; rw [S.child_eq n _ hp true,he]
  left_end := S.child_left
  right_end := S.child_right
  middle := S.child_middle

theorem vanishing_mesh : S.presentation.VanishingMesh := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨n,?_⟩
  intro p hp
  obtain ⟨w,rfl,rfl⟩ := (S.mem_level n p).mp hp
  exact ((le_abs_self _).trans
    (S.shrink w.length _ _ (push_agree w ones zeros))).trans_lt (by linarith)

theorem realization : S.presentation.limitSet = range L := by
  apply Subset.antisymm
  · intro x hx
    apply (isCompact_range S.continuous).isClosed.closure_eq ▸
      (show x ∈ closure (range L) from ?_)
    refine mem_closure_iff.mpr ?_
    intro U hU hu
    obtain ⟨n,p,hp,hs⟩ := S.presentation.small_box S.vanishing_mesh hx (hU.mem_nhds hu)
    obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
    exact ⟨_,hs ⟨le_rfl,(S.cyl_pos w).le⟩,push w zeros,rfl⟩
  · rintro _ ⟨s,rfl⟩
    apply mem_iInter.mpr
    intro n
    obtain ⟨w,hw,t,rfl⟩ := decompose n s
    exact (S.presentation.mem_stage n _).mpr ⟨_,(S.mem_level n _).mpr ⟨w,hw,rfl⟩,
      S.weak w (S.lower t),S.weak w (S.upper t)⟩

theorem frame_eq : S.frame = S.presentation.frame := by
  have h : ∀ A B : Frame, A.carrier = B.carrier → A.lo = B.lo → A.hi = B.hi → A = B := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
    dsimp
    rintro rfl rfl rfl
    rfl
  exact h _ _ S.realization.symm rfl rfl

theorem cantor : Perfect (range L) ∧ IsNowhereDense (range L) := by
  rw [← S.realization]
  exact ⟨S.presentation.perfect_of_mesh S.vanishing_mesh,
    S.presentation.nowhere_dense_of_mesh S.vanishing_mesh⟩

/-- A comparison of ratios at the root propagates to every finite prefix. -/
theorem transfer (τ : ℝ) (w : List Bool) {s t u v : Code}
    (hst : L s < L t) (huv : L u < L v)
    (hsize : τ * ((21/20)*(L t - L s)) ≤ L v - L u) :
    τ * (L (push w t) - L (push w s)) ≤ L (push w v) - L (push w u) := by
  have hpos : 0 < 21/20*(L t-L s) := mul_pos (by norm_num) (sub_pos.mpr hst)
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    τ * (L (push w t) - L (push w s)) * (21/20 * (L t-L s)) =
      (L (push w t)-L (push w s)) * (τ * (21/20*(L t-L s))) := by ring
    _ ≤ (L (push w t)-L (push w s)) * (L v-L u) :=
      mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr (S.order w s t hst).le)
    _ ≤ (21/20)*(L (push w v)-L (push w u))*(L t-L s) :=
      S.distortion w s t u v hst huv
    _ = (L (push w v)-L (push w u)) * (21/20 * (L t-L s)) := by ring

theorem thick (τ : ℝ) (ht : 0 ≤ τ)
    (hsize : τ * (21/20 * (1 - 2*ρ + 2/1000)) ≤ ρ-2/1000) :
    Thick S.frame τ := by
  let l := cons false ones
  let r := cons true zeros
  have hgap : L l < L r := S.first_sep ones zeros
  have hleft : ρ-2/1000 ≤ L l - L zeros := by
    unfold l
    linarith [S.left_end,S.low]
  have hright : ρ-2/1000 ≤ L ones-L r := by
    unfold r
    linarith [S.right_end,S.high]
  have hs : τ*(21/20*(L r-L l)) ≤ ρ-2/1000 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by norm_num : (0:ℝ) ≤ 21/20)) ht) hsize
    unfold r l
    linarith [S.left_end,S.right_end]
  have hρ : 0 < ρ-2/1000 := by rcases S.rate with h|h <;> linarith
  rw [S.frame_eq]
  apply RankedBridges.binary_thick S.presentation τ ht
  intro n p hp
  let w := S.address n p hp
  have hL := S.transfer τ w hgap (sub_pos.mp (hρ.trans_le hleft)) (hs.trans hleft)
  have hR := S.transfer τ w hgap (sub_pos.mp (hρ.trans_le hright)) (hs.trans hright)
  change τ*((S.child n p true).1-(S.child n p false).2) ≤
    (S.child n p false).2-(S.child n p false).1 ∧
    τ*((S.child n p true).1-(S.child n p false).2) ≤
    (S.child n p true).2-(S.child n p true).1
  rw [S.child_eq n p hp false,S.child_eq n p hp true]
  simp only [cyl,push_append,push,cons_zeros,cons_ones]
  exact ⟨hL,hR⟩

theorem thirds_thick (hr : ρ = 1/3) : Thick S.frame (9/10) :=
  S.thick _ (by norm_num) (by rw [hr]; norm_num)

theorem fifths_thick (hr : ρ = 2/5) : Thick S.frame (9/5) :=
  S.thick _ (by norm_num) (by rw [hr]; norm_num)

end LinkedHorseshoe.Flex.Control
