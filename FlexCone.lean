import FlexField
import FlexCode
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! Projective contraction and accumulated vertical expansion. -/
def near (A : Op) : Prop :=
  ∃ d ∈ Icc (3/10:ℝ) (2/5), ∃ g ∈ Icc (5/2:ℝ) 3,
    ‖A - QuadraticBirth.diagonal d g‖ ≤ 1/5000

theorem Field.near {C : System} (D : Field C) (b z w) : near (D.M b z w) :=
  ⟨_,D.hd,_,D.hg,D.bound b z w⟩

def axis (t : ℝ) : Plane := (t,1)
def vert (A : Op) (t : ℝ) := (A (axis t)).2
def slope (A : Op) (t : ℝ) := (A (axis t)).1 / vert A t

lemma norm_axis {t : ℝ} (h : |t| ≤ 1) : ‖axis t‖ = 1 := by
  simp [axis, Prod.norm_def,Real.norm_eq_abs,max_eq_right h]

lemma both {A B : Op} {ε : ℝ} (h : ‖A - B‖ ≤ ε) (z : Plane) :
    |(A z).1 - (B z).1| ≤ ε * ‖z‖ ∧ |(A z).2 - (B z).2| ≤ ε * ‖z‖ := by
  have he := ((A-B).le_opNorm z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [Prod.norm_def,max_le_iff] at he
  exact he

lemma coord {A : Op} (h : near A) (z : Plane) :
    |(A z).1| ≤ 2/5 * |z.1| + 1/5000*‖z‖ ∧
    5/2 * |z.2| - 1/5000*‖z‖ ≤ |(A z).2| ∧
    |(A z).2| ≤ 3*|z.2| + 1/5000*‖z‖ := by
  obtain ⟨d,hd,g,hg,h⟩ := h
  obtain ⟨ha,hb⟩ := both h z
  change |(A z).1 - d * z.1| ≤ _ at ha
  change |(A z).2 - g * z.2| ≤ _ at hb
  have hd' := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg z.1)
  have hg' := mul_le_mul_of_nonneg_right hg.1 (abs_nonneg z.2)
  have hg'' := mul_le_mul_of_nonneg_right hg.2 (abs_nonneg z.2)
  have hd₀ : |d * z.1| = d * |z.1| := by rw [abs_mul,abs_of_nonneg (by linarith [hd.1] : 0 ≤ d)]
  have hg₀ : |g * z.2| = g * |z.2| := by rw [abs_mul,abs_of_nonneg (by linarith [hg.1] : 0 ≤ g)]
  have ha' := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans ha)
  have hb' := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hb)
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma vert_bound {A : Op} {s : ℝ} (h : near A) (hs : |s| ≤ 1) :
    2 ≤ vert A s ∧ vert A s ≤ 301/100 := by
  obtain ⟨d,_,g,hg,h⟩ := h
  have hv := (both h (axis s)).2
  rw [norm_axis hs] at hv
  change |vert A s - g * 1| ≤ _ at hv
  constructor <;> linarith [hg.1,hg.2,(abs_le.mp hv).1,(abs_le.mp hv).2]

lemma slope_mul {A : Op} {s : ℝ} (h : near A) (hs : |s| ≤ 1) :
    slope A s * vert A s = (A (axis s)).1 :=
  div_mul_cancel₀ _ (by linarith [(vert_bound h hs).1])

lemma slope_small {A : Op} {s : ℝ} (h : near A) (hs : |s| ≤ 1/5000) :
    |slope A s| ≤ 1/5000 := by
  have h1 : |s| ≤ 1 := by linarith
  have hv := (vert_bound h h1).1
  have he := (coord h (axis s)).1
  rw [norm_axis h1] at he
  change _ ≤ 2/5 * |s| + _ at he
  rw [slope,abs_div,abs_of_pos (by linarith : 0 < vert A s),div_le_iff₀ (by linarith)]
  linarith

lemma split_step {A B : Op} {s t ε : ℝ} (ha : near A) (hb : near B)
    (hs : |s| ≤ 1/5000) (ht : |t| ≤ 1/5000) (he : ‖A-B‖ ≤ ε) :
    |vert A s - vert B t| ≤ ε + 1/5000*|s-t| ∧
    |slope A s - slope B t| ≤ ε + 1/2*|s-t| := by
  have hs' : |s| ≤ 1 := by linarith
  have ht' : |t| ≤ 1 := by linarith
  have hε := (norm_nonneg _).trans he
  have h1 := both he (axis t)
  rw [norm_axis ht'] at h1
  have hc := coord ha (axis s-axis t)
  have hnorm : ‖axis s-axis t‖ = |s-t| := by
    simp [Prod.norm_def,axis,Real.norm_eq_abs]
  rw [map_sub,hnorm] at hc
  simp only [Prod.fst_sub,Prod.snd_sub,show (axis s).1=s from rfl,
    show (axis t).1=t from rfl, show (axis s).2=1 from rfl,show (axis t).2=1 from rfl,
    sub_self,abs_zero] at hc
  have hx : |(A (axis s)).1 - (B (axis t)).1| ≤ 401/1000*|s-t| + ε := by
    linarith [abs_sub_le (A (axis s)).1 (A (axis t)).1 (B (axis t)).1,
      h1.1,hc.1,abs_nonneg (s-t)]
  have hy : |vert A s - vert B t| ≤ ε + 1/5000*|s-t| := by
    unfold vert
    linarith [abs_sub_le (A (axis s)).2 (A (axis t)).2 (B (axis t)).2,h1.2,hc.2.2]
  refine ⟨hy,?_⟩
  have hv := (vert_bound ha hs').1
  have hv' : 0 < vert A s := by linarith
  have h₂ := mul_le_mul (slope_small hb ht) hy (abs_nonneg _) (by norm_num)
  have hh : (slope A s - slope B t)*vert A s =
      (A (axis s)).1 - (B (axis t)).1 - slope B t*(vert A s - vert B t) := by
    rw [sub_mul,slope_mul ha hs',mul_sub,slope_mul hb ht']
    ring
  have h₄ := abs_sub ((A (axis s)).1 - (B (axis t)).1) (slope B t*(vert A s - vert B t))
  rw [← hh,abs_mul,abs_mul,abs_of_pos hv'] at h₄
  linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (slope A s-slope B t)),abs_nonneg (s-t)]

end LinkedHorseshoe.Flex
