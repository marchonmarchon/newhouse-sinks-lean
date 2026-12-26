import LeafHolonomy

/-!
# An implicit gap lemma on the product of two Cantor sets

The signed contact function D may depend on both labels. In particular,
there is no flatness requirement on the second lamination. A Lipschitz
envelope defines the implicit matching coordinate even where the second
Cantor set has gaps. No differentiable extension theorem is used.
-/
open NewhouseGap HolonomyThickness Set
noncomputable section
namespace Newhouse

structure Coupled (K J : Frame) where
  D : ℝ → ℝ → ℝ
  a : ℝ
  A : ℝ
  l : ℝ
  L : ℝ
  ha : 0 < a
  hA : 0 < A
  hl : 0 < l
  hL : 0 < L
  ordered : l ≤ L
  first : ∀ x ∈ K.carrier, ∀ z ∈ K.carrier, x ≤ z → ∀ y ∈ J.carrier,
    a * (z-x) ≤ D z y - D x y ∧ D z y - D x y ≤ A * (z-x)
  second : ∀ x ∈ K.carrier, ∀ y ∈ J.carrier, ∀ w ∈ J.carrier, y ≤ w →
    l * (D x y - D x w) ≤ w-y ∧ w-y ≤ L * (D x y - D x w)

namespace Coupled
variable {K J : Frame} (C : Coupled K J)

def cone (x y : ℝ) := y + min (C.l * C.D x y) (C.L * C.D x y)
def root (x : ℝ) := sSup (C.cone x '' J.carrier)

theorem upper {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier) :
    y + max (C.l * C.D x y) (C.L * C.D x y) ∈ upperBounds (C.cone x '' J.carrier) := by
  rintro _ ⟨w,hw,rfl⟩
  unfold cone
  rcases le_total w y with h|h
  · have he := (C.second x hx w hw y hy h).1
    linarith only [he,min_le_left (C.l * C.D x w) (C.L * C.D x w),
      le_max_left (C.l * C.D x y) (C.L * C.D x y)]
  · have he := (C.second x hx y hy w hw h).2
    linarith only [he,min_le_right (C.l * C.D x w) (C.L * C.D x w),
      le_max_right (C.l * C.D x y) (C.L * C.D x y)]

theorem bounded {x : ℝ} (hx : x ∈ K.carrier) : BddAbove (C.cone x '' J.carrier) :=
  ⟨_,C.upper hx J.lo_mem⟩

theorem sandwich {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier) :
    y + min (C.l * C.D x y) (C.L * C.D x y) ≤ C.root x ∧
    C.root x ≤ y + max (C.l * C.D x y) (C.L * C.D x y) :=
  ⟨le_csSup (C.bounded hx) (mem_image_of_mem _ hy),
    csSup_le ⟨_,mem_image_of_mem _ hy⟩ (C.upper hx hy)⟩

theorem negative {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier)
    (h : C.D x y < 0) : C.root x < y := by
  exact (C.sandwich hx hy).2.trans_lt (add_lt_of_neg_right _ (max_lt
    (mul_neg_of_pos_of_neg C.hl h) (mul_neg_of_pos_of_neg C.hL h)))

theorem positive {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier)
    (h : 0 < C.D x y) : y < C.root x :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (lt_min (mul_pos C.hl h) (mul_pos C.hL h)))
    (C.sandwich hx hy).1

theorem root_iff {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier) :
    C.root x = y ↔ C.D x y = 0 := by
  constructor
  · intro he
    rcases lt_trichotomy (C.D x y) 0 with h|h|h
    · exact ((C.negative hx hy h).ne he).elim
    · exact h
    · exact ((C.positive hx hy h).ne he.symm).elim
  · intro h
    have he := C.sandwich hx hy
    simp only [h,mul_zero,min_self,max_self,add_zero] at he
    exact le_antisymm he.2 he.1

private lemma min_shift {a b c d l h : ℝ}
    (h₁ : l ≤ c-a) (h₂ : l ≤ d-b) (h₃ : c-a ≤ h) (h₄ : d-b ≤ h) :
    l ≤ min c d - min a b ∧ min c d - min a b ≤ h := by
  constructor
  · apply le_sub_iff_add_le.mpr
    exact le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
  · apply sub_le_iff_le_add.mpr
    rcases le_total a b with hh|hh
    · rw [min_eq_left hh]; linarith [min_le_left c d]
    · rw [min_eq_right hh]; linarith [min_le_right c d]

theorem cone_secant {x z y : ℝ} (hx : x ∈ K.carrier) (hz : z ∈ K.carrier)
    (h : x ≤ z) (hy : y ∈ J.carrier) :
    C.l*C.a*(z-x) ≤ C.cone z y - C.cone x y ∧
    C.cone z y - C.cone x y ≤ C.L*C.A*(z-x) := by
  obtain ⟨h₁,h₂⟩ := C.first x hx z hz h y hy
  have hp := (mul_nonneg C.ha.le (sub_nonneg.mpr h)).trans h₁
  have hb := mul_le_mul_of_nonneg_right C.ordered hp
  have hlow := mul_le_mul_of_nonneg_left h₁ C.hl.le
  have hhi := mul_le_mul_of_nonneg_left h₂ C.hL.le
  simp only [cone,add_sub_add_left_eq_sub]
  apply min_shift <;> linarith only [hb,hlow,hhi]

theorem secant {x z : ℝ} (hx : x ∈ K.carrier) (hz : z ∈ K.carrier) (h : x ≤ z) :
    C.l*C.a*(z-x) ≤ C.root z - C.root x ∧ C.root z - C.root x ≤ C.L*C.A*(z-x) := by
  constructor
  · apply le_sub_comm.mp
    apply csSup_le ⟨_,mem_image_of_mem _ J.lo_mem⟩
    rintro _ ⟨y,hy,rfl⟩
    have ht : C.cone z y ≤ C.root z := (C.sandwich hz hy).1
    linarith only [ht,(C.cone_secant hx hz h hy).1]
  · apply sub_le_iff_le_add.mpr
    apply csSup_le ⟨_,mem_image_of_mem _ J.lo_mem⟩
    rintro _ ⟨y,hy,rfl⟩
    have ht : C.cone x y ≤ C.root x := (C.sandwich hx hy).1
    linarith only [ht,(C.cone_secant hx hz h hy).2]

theorem continuous : ContinuousOn C.root K.carrier := by
  let M : NNReal := ⟨C.L*C.A,(mul_pos C.hL C.hA).le⟩
  have h : LipschitzOnWith M C.root K.carrier := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx z hz
    simp only [Real.dist_eq]
    change |C.root x - C.root z| ≤ C.L*C.A*|x-z|
    have hh : ∀ p ∈ K.carrier, ∀ q ∈ K.carrier, p ≤ q →
        |C.root q - C.root p| ≤ C.L*C.A*|q-p| := by
      intro p hp q hq he
      have hs := C.secant hp hq he
      rw [abs_of_nonneg ((mul_nonneg (mul_pos C.hl C.ha).le (sub_nonneg.mpr he)).trans hs.1),
        abs_of_nonneg (sub_nonneg.mpr he)]
      exact hs.2
    rcases le_total z x with he|he
    · exact hh z hz x hx he
    · rw [abs_sub_comm,abs_sub_comm x z]; exact hh x hx z hz he
  exact h.continuousOn

def chart : OrderedChart K where
  f := C.root
  continuous := C.continuous
  m := C.l*C.a
  M := C.L*C.A
  m_pos := mul_pos C.hl C.ha
  M_pos := mul_pos C.hL C.hA
  secant := fun _ hx _ hz h => C.secant hx hz h

/-- A zero of a genuinely coupled function of two Cantor labels. -/
theorem zero (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hk : Thick K s) (hj : Thick J t)
    (margin : 1 ≤ (C.l*C.a/(C.L*C.A)*s)*t)
    (lo : C.D K.lo J.lo < 0) (mid : 0 < C.D K.hi J.lo)
    (hi : C.D K.hi J.hi < 0) :
    ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, C.D x y = 0 := by
  obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ := gap_lemma_interleaved_ge C.chart.imageFrame J _ _
    (mul_pos (div_pos C.chart.m_pos C.chart.M_pos) hs) ht margin
    (C.chart.image_thick s hs.le hk) hj (C.negative K.lo_mem J.lo_mem lo)
    (C.positive K.hi_mem J.lo_mem mid) (C.negative K.hi_mem J.hi_mem hi)
  exact ⟨x,hx,y,hy,(C.root_iff hx hy).mp hxy⟩

end Coupled
end Newhouse
