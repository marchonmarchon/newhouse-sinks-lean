import FlexHolonomy
import FlexPlacement
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! Compare subinterval ratios after an arbitrary common itinerary. -/
namespace Field
variable {C : System} {ρ : ℝ} (D : Field C)

lemma end_leaf (C : System) (a : I) (w : List Bool) (s : Code) :
    Y C (push w s) a w.length = leaf C s (C.base (push w s) a w.length) := by
  have hd : dropWord (push w s) w.length = s := by
    funext i
    exact (congrArg (push w s) (Nat.add_comm w.length i)).trans (push_tail w s i)
  have h := C.leaf_tail (push w s) a w.length
  rw [hd] at h
  exact congrArg Subtype.val h.symm

private lemma arithmetic {X Y H : ℝ} (hx : 0 < X)
    (hl : 99/100*X ≤ H) (hu : H ≤ 1011/1000*X)
    (he : |Y-H| ≤ 1/5000*(1/5000*|Y|)) :
    989/1000 * X ≤ Y ∧ Y ≤ 1012/1000 * X := by
  rcases le_total 0 Y with h|h
  · rw [abs_of_nonneg h] at he
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [abs_of_nonpos h] at he
  exfalso
  linarith [(abs_le.mp he).1]

theorem gap (H : SplitBound C) (a : I) (w : List Bool) (s t : Code)
    (h : leaf C t a < leaf C s a) :
    let X := leaf C s a - leaf C t a
    let Y := (leaf C (push w s) a - leaf C (push w t) a)*
      D.mass (push w s) (push w t) a w.length
    989/1000*X ≤ Y ∧ Y ≤ 1012/1000*X := by
  obtain ⟨he,hb⟩ := D.separation a (push_agree w s t)
  let u := C.base (push w s) a w.length
  let v := C.base (push w t) a w.length
  obtain ⟨hl,hu⟩ := D.holonomy H s t a u h
  dsimp only
  rw [← he,end_leaf,end_leaf]
  refine arithmetic (sub_pos.mpr h) hl hu ?_
  rw [end_leaf,end_leaf] at hb
  change |leaf C s u - leaf C t v - (leaf C s u - leaf C t u)| ≤ _
  rw [show leaf C s u - leaf C t v - (leaf C s u - leaf C t u) =
      leaf C t u - leaf C t v by ring]
  exact (D.leaf_slope t u v).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

include D in
theorem ordered (H : SplitBound C) (a : I) (w : List Bool) (s t : Code)
    (h : leaf C s a < leaf C t a) : leaf C (push w s) a < leaf C (push w t) a := by
  have hp := (mul_pos (by norm_num : (0:ℝ) < 989/1000) (sub_pos.mpr h)).trans_le
    (D.gap H a w t s h).1
  exact sub_pos.mp (pos_of_mul_pos_left hp (D.mass_pos _ _ _ _).le)

private lemma fractions {a b c d m n : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hm : 0 < m) (hab : a*m ≤ 1012/1000*b) (hcd : 989/1000*d ≤ c*n)
    (hc : 0 < c) (h : 996/1000*n ≤ m) :
    a*d ≤ 21/20*c*b := by
  apply le_of_mul_le_mul_right _ hm
  have h2 := mul_le_mul_of_nonneg_right hcd (mul_pos ha hm).le
  have h3 := mul_le_mul_of_nonneg_left h hc.le
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos ha hm).le
  have h5 := mul_le_mul_of_nonneg_left hab (mul_pos hc hm).le
  have h6 := mul_pos (mul_pos ha hd) hm
  linarith only [h2,h4,h5,h6]

include D in
theorem control {ρ : ℝ} (E : Placement C ρ) (a : I) :
    Control ρ (fun s => leaf C s a) := by
  have H : SplitBound C := E.opposite
  apply E.control a _ (D.ordered H a)
  · intro w s t u v hs hu
    exact fractions (sub_pos.mpr (D.ordered H a w s t hs)) (sub_pos.mpr hu)
      (D.mass_pos _ _ _ _) (D.gap H a w t s hs).2 (D.gap H a w v u hu).1
      (sub_pos.mpr (D.ordered H a w u v hu)) (D.along v u t s a w)
  · intro n s t hag
    have he := common D.sm a hag n 0 (by omega)
    rw [Prod.dist_eq] at he
    exact (max_le_iff.mp he).2
end Field

end LinkedHorseshoe.Flex
