import Mathlib.Dynamics.PeriodicPts.Defs
import BoundedDistortion
import RankedBridges

noncomputable section

/-! Realization of a thick interval presentation by two increasing inverse
branches. No affine formula or a pre-existing presentation is assumed.
The two branches must be constructed from a concrete dynamical system in
applications; that higher-dimensional geometric step is separate. -/
namespace DynamicalCantor
open Set NewhouseGap CantorRefinement LocalThickness BoundedDistortion

structure System extends Branches where
  left_zero : f false 0 = 0
  right_one : f true 1 = 1
  gap : f false 1 < f true 0

variable (S : System)

noncomputable def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (false :: ·) ∪ (words n).image (true :: ·)

theorem mem_words (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  classical
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem split_last (w : List Bool) (h : w ≠ []) :
    ∃ v b, w = v ++ [b] := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons a w ih =>
    by_cases he : w = []
    · subst w; exact ⟨[],a,rfl⟩
    · obtain ⟨v,b,hv⟩ := ih he
      exact ⟨a::v,b,by simp [hv]⟩

theorem zero_mem : (0 : ℝ) ∈ I := by norm_num [I]
theorem one_mem : (1 : ℝ) ∈ I := by norm_num [I]

namespace System

def cyl (w : List Bool) : Segment := (S.toBranches.word w 0, S.toBranches.word w 1)

theorem cyl_pos (w : List Bool) : (S.cyl w).1 < (S.cyl w).2 :=
  S.toBranches.word_strict w zero_mem one_mem (by norm_num)

theorem branch_le (b : Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
    S.toBranches.f b x ≤ S.toBranches.f b y := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (S.toBranches.word_strict [b] hx hy h).le
  · rfl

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
      have hw0 := S.toBranches.word_maps w zero_mem
      have hw1 := S.toBranches.word_maps w one_mem
      have hv0 := S.toBranches.word_maps v zero_mem
      have hv1 := S.toBranches.word_maps v one_mem
      by_cases he : a = b
      · subst b
        have htail : w ≠ v := fun e => hne (by rw [e])
        have hlen' : w.length = v.length := by simpa using hlen
        rcases ih v hlen' htail with h | h
        · exact Or.inl (S.toBranches.word_strict [a] hw1 hv0 h)
        · exact Or.inr (S.toBranches.word_strict [a] hv1 hw0 h)
      · cases a <;> cases b
        · exact False.elim (he rfl)
        · exact Or.inl ((S.branch_le false hw1 one_mem hw1.2).trans_lt
            (S.gap.trans_le (S.branch_le true zero_mem hv0 hv0.1)))
        · exact Or.inr ((S.branch_le false hv1 one_mem hv1.2).trans_lt
            (S.gap.trans_le (S.branch_le true zero_mem hw0 hw0.1)))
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
  calc
    (S.cyl (S.address n p hp ++ [false])).1 = S.toBranches.word (S.address n p hp) (S.toBranches.f false 0) := S.toBranches.word_append _ _ _
    _ = (S.cyl (S.address n p hp)).1 := by simp [S.left_zero,cyl]
    _ = p.1 := congrArg Prod.fst (S.address_cyl n p hp)

theorem child_right (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.child n p true).2 = p.2 := by
  rw [S.child_eq n p hp true]
  calc
    (S.cyl (S.address n p hp ++ [true])).2 = S.toBranches.word (S.address n p hp) (S.toBranches.f true 1) := S.toBranches.word_append _ _ _
    _ = (S.cyl (S.address n p hp)).2 := by simp [S.right_one,cyl]
    _ = p.2 := congrArg Prod.snd (S.address_cyl n p hp)

theorem child_middle (n : ℕ) (p : Segment) (hp : p ∈ S.level n) :
    (S.child n p false).2 < (S.child n p true).1 := by
  rw [S.child_eq n p hp false,S.child_eq n p hp true]
  change S.toBranches.word (S.address n p hp ++ [false]) 1 < S.toBranches.word (S.address n p hp ++ [true]) 0
  rw [S.toBranches.word_append,S.toBranches.word_append]
  exact S.toBranches.word_strict _ (S.toBranches.maps false one_mem) (S.toBranches.maps true zero_mem) S.gap

/-- The concrete nested intervals, built by composing actual branch maps. -/
noncomputable def presentation : Presentation where
  root := (0,1)
  level := S.level
  left := fun n p => S.child n p false
  right := fun n p => S.child n p true
  zero := by classical simp [level,words,cyl,BoundedDistortion.word]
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

def g : ℝ := S.toBranches.f true 0 - S.toBranches.f false 1
def l : ℝ := S.toBranches.f false 1
def r : ℝ := 1 - S.toBranches.f true 0

theorem g_pos : 0 < S.g := sub_pos.mpr S.gap

theorem l_pos : 0 < S.l := by
  have h := S.toBranches.word_strict [false] zero_mem one_mem (by norm_num)
  change S.toBranches.f false 0 < S.toBranches.f false 1 at h
  simpa [l,S.left_zero] using h

theorem r_pos : 0 < S.r := by
  have h := S.toBranches.word_strict [true] zero_mem one_mem (by norm_num)
  change S.toBranches.f true 0 < S.toBranches.f true 1 at h
  rw [S.right_one] at h
  exact sub_pos.mpr h

theorem width_bound (w : List Bool) : span (S.cyl w) ≤ S.toBranches.ρ ^ w.length := by
  have h := S.toBranches.word_sub_le w zero_mem one_mem (by norm_num)
  simpa [span,cyl] using h

/-- Uniform interval bounds transfer the basic branch geometry to every
cylinder, including all levels of the non-affine construction. -/
theorem cylinder_ratios (w : List Bool) :
    let P := span (S.cyl w)
    let G := S.toBranches.word w (S.toBranches.f true 0) - S.toBranches.word w (S.toBranches.f false 1)
    let A := S.toBranches.word w (S.toBranches.f false 1) - S.toBranches.word w 0
    let Z := S.toBranches.word w 1 - S.toBranches.word w (S.toBranches.f true 0)
    S.g * P ≤ S.toBranches.D * G ∧ G ≤ S.toBranches.D * P * S.g ∧
      A ≤ S.toBranches.D * P * S.l ∧ Z ≤ S.toBranches.D * P * S.r ∧
      G * S.l ≤ S.toBranches.D * A * S.g ∧ G * S.r ≤ S.toBranches.D * Z * S.g := by
  dsimp only
  have hL := S.toBranches.maps false one_mem
  have hR := S.toBranches.maps true zero_mem
  have h0 : (0 : ℝ) < 1 := by norm_num
  have hl := S.l_pos
  have hr := S.r_pos
  have hgl := S.toBranches.interval_distortion w zero_mem one_mem hL hR h0 S.gap
  have hgu := S.toBranches.interval_distortion w hL hR zero_mem one_mem S.gap h0
  have hA := S.toBranches.interval_distortion w zero_mem hL zero_mem one_mem hl h0
  have hZ := S.toBranches.interval_distortion w hR one_mem zero_mem one_mem (sub_pos.mp hr) h0
  have hAL := S.toBranches.interval_distortion w hL hR zero_mem hL S.gap hl
  have hZR := S.toBranches.interval_distortion w hL hR hR one_mem S.gap (sub_pos.mp hr)
  unfold span cyl g l r
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hgl
  · simpa using hgu
  · simpa using hA
  · simpa using hZ
  · simpa using hAL
  · simpa using hZR


theorem word_le (w : List Bool) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a ≤ b) :
    S.toBranches.word w a ≤ S.toBranches.word w b := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (S.toBranches.word_strict w ha hb h).le
  · rfl

theorem cyl_nested (w v : List Bool) : box (S.cyl (w ++ v)) ⊆ box (S.cyl w) := by
  have h0 := S.toBranches.word_maps v zero_mem
  have h1 := S.toBranches.word_maps v one_mem
  intro x hx
  change S.toBranches.word (w ++ v) 0 ≤ x ∧ x ≤ S.toBranches.word (w ++ v) 1 at hx
  rw [S.toBranches.word_append,S.toBranches.word_append] at hx
  exact ⟨(S.word_le w zero_mem h0 h0.1).trans hx.1,
    hx.2.trans (S.word_le w h1 one_mem h1.2)⟩

/-- A descendant cylinder really has the ancestor's symbolic prefix. -/
theorem prefix_of_nested (w v : List Bool) (hl : w.length ≤ v.length)
    (hsub : box (S.cyl v) ⊆ box (S.cyl w)) :
    ∃ u, v = w ++ u := by
  let p := v.take w.length
  let u := v.drop w.length
  have hp : p.length = w.length := by simp [p,Nat.min_eq_left hl]
  have hv : p ++ u = v := List.take_append_drop _ _
  have hsub' : box (S.cyl v) ⊆ box (S.cyl p) := by
    rw [← hv]
    exact S.cyl_nested p u
  have hx : (S.cyl v).1 ∈ box (S.cyl v) := ⟨le_rfl,(S.cyl_pos v).le⟩
  have hw := hsub hx
  have hpp := hsub' hx
  have he : p = w := by
    by_contra hne
    rcases S.cyl_sep p w hp hne with h | h
    · exact (not_lt_of_ge (hw.1.trans hpp.2)) h
    · exact (not_lt_of_ge (hpp.1.trans hw.2)) h
  exact ⟨u,by simpa [he] using hv.symm⟩

def gapWidth (w : List Bool) : ℝ := S.toBranches.word w (S.toBranches.f true 0) - S.toBranches.word w (S.toBranches.f false 1)

theorem gapWidth_pos (w : List Bool) : 0 < S.gapWidth w :=
  sub_pos.mpr (S.toBranches.word_strict w (S.toBranches.maps false one_mem) (S.toBranches.maps true zero_mem) S.gap)

theorem D_pos : 0 < S.toBranches.D := Real.exp_pos _

/-- Direct distortion estimate: a descendant gap is at most D rho^k
of the ancestral gap, with just ONE distortion factor. -/
theorem descendant_gap_bound (w v : List Bool) :
    S.gapWidth (w ++ v) ≤ S.toBranches.D * S.toBranches.ρ ^ v.length * S.gapWidth w := by
  let a := S.toBranches.f false 1
  let b := S.toBranches.f true 0
  have ha : a ∈ I := S.toBranches.maps false one_mem
  have hb : b ∈ I := S.toBranches.maps true zero_mem
  have hab : a < b := S.gap
  have hc := S.toBranches.word_maps v ha
  have hd := S.toBranches.word_maps v hb
  have hcd := S.toBranches.word_strict v ha hb hab
  have hD := S.toBranches.interval_distortion w hc hd ha hb hcd hab
  have hcontract := S.toBranches.word_sub_le v ha hb hab
  have hpos : 0 ≤ S.toBranches.D * (S.toBranches.word w b - S.toBranches.word w a) :=
    mul_nonneg S.D_pos.le (S.gapWidth_pos w).le
  refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hab)
  calc
    S.gapWidth (w ++ v) * (b-a) ≤
        S.toBranches.D * (S.toBranches.word w b - S.toBranches.word w a) * (S.toBranches.word v b - S.toBranches.word v a) := by
      unfold gapWidth
      rw [S.toBranches.word_append,S.toBranches.word_append]
      exact hD
    _ ≤ S.toBranches.D * (S.toBranches.word w b - S.toBranches.word w a) * (S.toBranches.ρ ^ v.length * (b-a)) :=
      mul_le_mul_of_nonneg_left hcontract hpos
    _ = (S.toBranches.D * S.toBranches.ρ ^ v.length * S.gapWidth w) * (b-a) := by
      change _ = _
      unfold gapWidth
      dsimp [a,b]
      ring

theorem descendant_gap_strict (w v : List Bool) (hv : v ≠ []) (hsmall : S.toBranches.D * S.toBranches.ρ < 1) :
    S.gapWidth (w ++ v) < S.gapWidth w := by
  have hpow : S.toBranches.ρ ^ v.length ≤ S.toBranches.ρ := by
    cases v with
    | nil => exact False.elim (hv rfl)
    | cons b v =>
      rw [List.length_cons,pow_succ]
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_one₀ S.toBranches.ρ_pos.le S.toBranches.ρ_lt.le : S.toBranches.ρ ^ v.length ≤ 1) S.toBranches.ρ_pos.le
  calc
    _ ≤ S.toBranches.D * S.toBranches.ρ ^ v.length * S.gapWidth w := S.descendant_gap_bound w v
    _ ≤ S.toBranches.D * S.toBranches.ρ * S.gapWidth w := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow S.D_pos.le) (S.gapWidth_pos w).le
    _ < S.gapWidth w := by
      simpa using mul_lt_mul_of_pos_right hsmall (S.gapWidth_pos w)

theorem presentation_gap (n : ℕ) (p : Segment) (hp : p ∈ S.presentation.level n) :
    (S.presentation.splitGap n p hp).width = S.gapWidth (S.address n p hp) := by
  change (S.child n p true).1 - (S.child n p false).2 = _
  rw [S.child_eq n p hp true,S.child_eq n p hp false]
  change S.toBranches.word (S.address n p hp ++ [true]) 0 -
    S.toBranches.word (S.address n p hp ++ [false]) 1 = _
  rw [S.toBranches.word_append,S.toBranches.word_append]
  rfl

/-- The local-smallness criterion follows for the actual inverse-branch
presentation from D rho < 1, rather than the coarser D^3 ratio condition. -/
theorem presentation_descendants (hsmall : S.toBranches.D * S.toBranches.ρ < 1) :
    DescendantSmall S.presentation := by
  intro n p hp c hc m q hq hnm hsub
  let w := S.address n p hp
  let v := S.address m q hq
  have hw : w.length = n := S.address_length n p hp
  have hv : v.length = m := S.address_length m q hq
  obtain ⟨b,hc'⟩ : ∃ b, c = S.cyl (w ++ [b]) := by
    change c = S.child n p false ∨ c = S.child n p true at hc
    rcases hc with he | he
    · exact ⟨false,he.trans (S.child_eq n p hp false)⟩
    · exact ⟨true,he.trans (S.child_eq n p hp true)⟩
  have hvq : S.cyl v = q := S.address_cyl m q hq
  have hsub' : box (S.cyl v) ⊆ box (S.cyl (w ++ [b])) := by
    rw [hvq,← hc']
    exact hsub
  have hlen : (w ++ [b]).length ≤ v.length := by
    simpa [hw,hv] using (show n+1 ≤ m by omega)
  obtain ⟨u,hu⟩ := S.prefix_of_nested (w ++ [b]) v hlen hsub'
  have hprefix : v = w ++ (b::u) := by simpa [List.append_assoc] using hu
  rw [S.presentation_gap n p hp,S.presentation_gap m q hq]
  change S.gapWidth v < S.gapWidth w
  rw [hprefix]
  exact S.descendant_gap_strict w (b::u) (by simp) hsmall

/-- Ranked bridges give the geometric thickness bound without imposing
a separate small-distortion condition on descendant gaps. -/
theorem dynamical_thickness_ranked (τ : ℝ) (hτ : 0 ≤ τ)
    (hleft : τ * (S.toBranches.D * S.g) ≤ S.l)
    (hright : τ * (S.toBranches.D * S.g) ≤ S.r) : Thick S.presentation.frame τ := by
  apply RankedBridges.binary_thick S.presentation τ hτ
  intro n p hp
  let w := S.address n p hp
  have hgap := S.presentation_gap n p hp
  have hL := (S.cylinder_ratios w).2.2.2.2.1
  have hR := (S.cylinder_ratios w).2.2.2.2.2
  let A := S.toBranches.word w (S.toBranches.f false 1) - S.toBranches.word w 0
  let Z := S.toBranches.word w 1 - S.toBranches.word w (S.toBranches.f true 0)
  change S.gapWidth w * S.l ≤ S.toBranches.D * A * S.g at hL
  change S.gapWidth w * S.r ≤ S.toBranches.D * Z * S.g at hR
  have hg : 0 < S.toBranches.D * S.g := mul_pos S.D_pos S.g_pos
  have hleft' : τ * S.gapWidth w ≤ A := by
    refine le_of_mul_le_mul_right ?_ hg
    calc
      τ * S.gapWidth w * (S.toBranches.D * S.g) = S.gapWidth w * (τ * (S.toBranches.D * S.g)) := by ring
      _ ≤ S.gapWidth w * S.l := mul_le_mul_of_nonneg_left hleft (S.gapWidth_pos w).le
      _ ≤ S.toBranches.D * A * S.g := hL
      _ = A * (S.toBranches.D * S.g) := by ring
  have hright' : τ * S.gapWidth w ≤ Z := by
    refine le_of_mul_le_mul_right ?_ hg
    calc
      τ * S.gapWidth w * (S.toBranches.D * S.g) = S.gapWidth w * (τ * (S.toBranches.D * S.g)) := by ring
      _ ≤ S.gapWidth w * S.r := mul_le_mul_of_nonneg_left hright (S.gapWidth_pos w).le
      _ ≤ S.toBranches.D * Z * S.g := hR
      _ = Z * (S.toBranches.D * S.g) := by ring
  rw [hgap]
  change τ * S.gapWidth w ≤ span (S.child n p false) ∧
    τ * S.gapWidth w ≤ span (S.child n p true)
  rw [S.child_eq n p hp false,S.child_eq n p hp true]
  change τ * S.gapWidth w ≤ span (S.cyl (w ++ [false])) ∧
    τ * S.gapWidth w ≤ span (S.cyl (w ++ [true]))
  unfold span cyl
  dsimp only
  rw [S.toBranches.word_append,S.toBranches.word_append,S.toBranches.word_append,S.toBranches.word_append]
  change τ * S.gapWidth w ≤ S.toBranches.word w (S.toBranches.f false 1) - S.toBranches.word w (S.toBranches.f false 0) ∧
    τ * S.gapWidth w ≤ S.toBranches.word w (S.toBranches.f true 1) - S.toBranches.word w (S.toBranches.f true 0)
  rw [S.left_zero,S.right_one]
  exact ⟨hleft',hright'⟩

theorem dynamical_thickness (τ : ℝ) (_hτ : 0 ≤ τ)
    (_hsmall : S.toBranches.D * S.toBranches.ρ < 1)
    (hleft : τ * (S.toBranches.D * S.g) ≤ S.l)
    (hright : τ * (S.toBranches.D * S.g) ≤ S.r) : Thick S.presentation.frame τ :=
  S.dynamical_thickness_ranked τ _hτ hleft hright

theorem vanishing_mesh : S.presentation.VanishingMesh := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε S.toBranches.ρ_lt
  refine ⟨n,?_⟩
  intro p hp
  obtain ⟨w,hw,rfl⟩ := (S.mem_level n p).mp hp
  change span (S.cyl w) < ε
  exact lt_of_le_of_lt (S.width_bound w) (by rwa [hw])

theorem dynamical_cantor :
    Perfect S.presentation.limitSet ∧ IsNowhereDense S.presentation.limitSet :=
  ⟨S.presentation.perfect_of_mesh S.vanishing_mesh,
    S.presentation.nowhere_dense_of_mesh S.vanishing_mesh⟩

open Function Topology

/-- The forward map on the two disjoint inverse-branch images. Its value
outside those images is immaterial to the coded orbits. -/
def forward (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ y ∈ I, ∃ b : Bool, S.toBranches.f b y = x then h.choose else 0

theorem branches_disjoint {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    S.toBranches.f false x < S.toBranches.f true y :=
  (S.branch_le false hx one_mem hx.2).trans_lt
    (S.gap.trans_le (S.branch_le true zero_mem hy hy.1))

theorem forward_branch (b : Bool) {x : ℝ} (hx : x ∈ I) :
    S.forward (S.toBranches.f b x) = x := by
  classical
  have h : ∃ y ∈ I, ∃ c : Bool, S.toBranches.f c y = S.toBranches.f b x :=
    ⟨x,hx,b,rfl⟩
  unfold forward
  rw [dif_pos h]
  obtain ⟨hy,c,hc⟩ := h.choose_spec
  have he : c = b := by
    cases c <;> cases b
    · rfl
    · exact False.elim ((S.branches_disjoint hy hx).ne hc)
    · exact False.elim ((S.branches_disjoint hx hy).ne' hc)
    · rfl
  subst c
  rcases lt_trichotomy h.choose x with hlt | heq | hgt
  · exact False.elim ((S.toBranches.word_strict [b] hy hx hlt).ne hc)
  · exact heq
  · exact False.elim ((S.toBranches.word_strict [b] hx hy hgt).ne' hc)

theorem forward_word (w : List Bool) {x : ℝ} (hx : x ∈ I) :
    S.forward^[w.length] (S.toBranches.word w x) = x := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,iterate_succ_apply]
    change S.forward^[w.length] (S.forward (S.toBranches.f b (S.toBranches.word w x))) = x
    rw [S.forward_branch b (S.toBranches.word_maps w hx)]
    exact ih

theorem word_in_cylinder (w : List Bool) {x : ℝ} (hx : x ∈ I) :
    S.toBranches.word w x ∈ box (S.cyl w) :=
  ⟨S.word_le w zero_mem hx hx.1,S.word_le w hx one_mem hx.2⟩

theorem word_stage (w : List Bool) (n : ℕ) {x : ℝ}
    (hx : x ∈ S.presentation.stage n) :
    S.toBranches.word w x ∈ S.presentation.stage (w.length+n) := by
  obtain ⟨p,hp,hxp⟩ := (S.presentation.mem_stage _ _).mp hx
  obtain ⟨v,hv,rfl⟩ := (S.mem_level _ _).mp hp
  have hxI : x ∈ I := by
    have ht := S.presentation.stage_nested (Nat.zero_le n) hx
    rw [S.presentation.stage_zero] at ht
    exact ht
  refine (S.presentation.mem_stage _ _).mpr
    ⟨S.cyl (w ++ v), (S.mem_level _ _).mpr ⟨w ++ v,by simp [hv],rfl⟩, ?_⟩
  change S.toBranches.word (w++v) 0 ≤ S.toBranches.word w x ∧
    S.toBranches.word w x ≤ S.toBranches.word (w++v) 1
  rw [S.toBranches.word_append,S.toBranches.word_append]
  exact ⟨S.word_le w (S.toBranches.word_maps v zero_mem) hxI hxp.1,
    S.word_le w hxI (S.toBranches.word_maps v one_mem) hxp.2⟩

/-- Every nonempty itinerary closes on a point of the actual limit set. -/
theorem close_word (w : List Bool) (hw : 0 < w.length) :
    ∃ x ∈ S.presentation.limitSet, x ∈ I ∧ S.toBranches.word w x = x := by
  have hc : ContinuousOn (S.toBranches.word w) I :=
    fun x hx => (S.toBranches.word_deriv w hx).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun x => x - S.toBranches.word w x) I :=
    continuousOn_id.sub hc
  have hzero : (0 : ℝ) ∈ Icc (0 - S.toBranches.word w 0) (1 - S.toBranches.word w 1) :=
    ⟨sub_nonpos.mpr (S.toBranches.word_maps w zero_mem).1,
      sub_nonneg.mpr (S.toBranches.word_maps w one_mem).2⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hs hzero
  have hfix : S.toBranches.word w x = x := (sub_eq_zero.mp he).symm
  refine ⟨x,mem_iInter.mpr ?_,hx,hfix⟩
  intro n
  induction n with
  | zero => rw [S.presentation.stage_zero]; exact hx
  | succ n ih =>
    have h := S.word_stage w n ih
    rw [hfix] at h
    exact S.presentation.stage_nested (show n+1 ≤ w.length+n by omega) h

private theorem left_run (N k : ℕ) (hk : k ≤ N) {x : ℝ} (hx : x ∈ I) :
    S.forward^[k] (S.toBranches.word (List.replicate N false) x) =
      S.toBranches.word (List.replicate (N-k) false) x := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [List.replicate_succ,iterate_succ_apply]
      change S.forward^[k] (S.forward (S.toBranches.f false
        (S.toBranches.word (List.replicate N false) x))) = _
      rw [S.forward_branch false (S.toBranches.word_maps _ hx), Nat.succ_sub_succ_eq_sub]
      exact ih N (by omega)

/-- An initial right branch followed by N left branches rules out every
return time between 1 and N. -/
theorem marker_no_return (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) {x : ℝ} (hx : x ∈ I) :
    ¬ IsPeriodicPt S.forward k (S.toBranches.word (true :: List.replicate N false) x) := by
  intro h
  cases k with
  | zero => omega
  | succ k =>
    change S.forward^[k+1] (S.toBranches.f true
      (S.toBranches.word (List.replicate N false) x)) =
      S.toBranches.f true (S.toBranches.word (List.replicate N false) x) at h
    rw [iterate_succ_apply, S.forward_branch true (S.toBranches.word_maps _ hx),
      S.left_run N k (by omega) hx] at h
    obtain ⟨m,hm⟩ : ∃ m, N-k = m+1 := ⟨N-k-1,by omega⟩
    rw [hm,List.replicate_succ] at h
    exact (S.branches_disjoint (S.toBranches.word_maps (List.replicate m false) hx)
      (S.toBranches.word_maps (List.replicate N false) hx)).ne h

/-- In every cylinder one can prescribe a strict lower bound on the
*least* period for the expanding map. -/
theorem long_period_in_cylinder (v : List Bool) (N : ℕ) :
    ∃ y ∈ S.presentation.limitSet, y ∈ box (S.cyl v) ∧ N < minimalPeriod S.forward y := by
  let u := true :: List.replicate N false
  let w := v ++ u
  have hw : 0 < w.length := by simp [w,u]
  obtain ⟨y,hy,hyI,hfix⟩ := S.close_word w hw
  have hpre : y = S.toBranches.word v (S.toBranches.word u y) :=
    hfix.symm.trans (S.toBranches.word_append v u y)
  have hu := S.toBranches.word_maps u hyI
  have hv : S.forward^[v.length] y = S.toBranches.word u y :=
    (congrArg (S.forward^[v.length]) hpre).trans (S.forward_word v hu)
  have hper : IsPeriodicPt S.forward w.length y :=
    (congrArg (S.forward^[w.length]) hfix.symm).trans (S.forward_word w hyI)
  refine ⟨y,hy,?_,?_⟩
  · exact hpre.symm ▸ S.word_in_cylinder v hu
  · by_contra! hsmall
    have hp := (isPeriodicPt_minimalPeriod S.forward y).apply_iterate v.length
    rw [hv] at hp
    exact S.marker_no_return N _ (hper.minimalPeriod_pos hw) hsmall hyI hp

/-- Long-period labels are dense for the expanding map on the Cantor set. -/
theorem dense_long_periodic (N : ℕ) :
    Dense {x : ↥S.presentation.limitSet | N < minimalPeriod S.forward x.val} := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨x,hx⟩
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  have hx' : x.val ∈ U := hx
  obtain ⟨n,p,hp,hsub⟩ := S.presentation.small_box S.vanishing_mesh x.property
    (hU.mem_nhds hx')
  obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
  obtain ⟨y,hy,hbox,hn⟩ := S.long_period_in_cylinder w N
  exact ⟨⟨y,hy⟩,hsub hbox,hn⟩

end System

export System (cyl cyl_pos branch_le cyl_sep cyl_inj
  level mem_level address address_length address_cyl
  address_unique child child_eq child_mem child_left
  child_right child_middle presentation g l
  r g_pos l_pos r_pos width_bound
  cylinder_ratios word_le cyl_nested prefix_of_nested gapWidth
  gapWidth_pos D_pos descendant_gap_bound descendant_gap_strict presentation_gap
  presentation_descendants dynamical_thickness_ranked dynamical_thickness
  vanishing_mesh dynamical_cantor forward branches_disjoint forward_branch
  forward_word word_in_cylinder word_stage close_word marker_no_return
  long_period_in_cylinder dense_long_periodic)

end DynamicalCantor

end
