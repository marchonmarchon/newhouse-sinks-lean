import FlexCompare
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

namespace Field
variable {C : System} (D : Field C)
include D in
theorem y_close (s : Code) (a b : I) (n : ℕ) :
    |Y C s a n - Y C s b n| ≤ 1/2500 := by
  have h := D.leaf_slope (dropWord s n) (C.base s a n) (C.base s b n)
  have h' := width (C.base s a n) (C.base s b n)
  change |(C.base s a n).val - (C.base s b n).val| ≤ 2 at h'
  unfold leaf at h
  rw [C.leaf_tail,C.leaf_tail] at h
  exact h.trans (by linarith)

def SplitBound (C : System) : Prop := ∀ (s t : Code) (a : I) (n : ℕ),
  s n ≠ t n → Y C t a n < Y C s a n → 19/100 ≤ Y C s a n-Y C t a n

include D in
theorem lower (H : SplitBound C) (s t : Code) (a b : I) (h : leaf C t a < leaf C s a) :
    99/100*(leaf C s a-leaf C t a) ≤ leaf C s b-leaf C t b := by
  have hne : s ≠ t := fun h' => (h' ▸ h : leaf C t a < leaf C t a).false
  obtain ⟨w,u,v,rfl,rfl,huv⟩ := first_diff hne
  let s := push w u
  let t := push w v
  let n := w.length
  have diff : s n ≠ t n := by
    rw [show s n = u 0 by simpa using push_tail w u 0,
        show t n = v 0 by simpa using push_tail w v 0]
    exact huv
  have ha := (D.separation a (push_agree w u v)).1
  have hb := (D.separation b (push_agree w u v)).1
  have hv : Y C t a n < Y C s a n :=
    sub_pos.mp (ha.symm ▸ mul_pos (sub_pos.mpr h) (D.mass_pos s t a n))
  have hy := H s t a n diff hv
  have ht := abs_le.mp (D.y_close t a b n)
  have hs := abs_le.mp (D.y_close s a b n)
  have he : 995/1000*(Y C s a n-Y C t a n) ≤ Y C s b n - Y C t b n := by linarith
  rw [ha,hb] at he
  apply le_of_mul_le_mul_right _ (D.mass_pos s t b n)
  have hm := mul_le_mul_of_nonneg_left (D.across s t b a n) (sub_pos.mpr h).le
  have hp := mul_pos (sub_pos.mpr h) (D.mass_pos s t b n)
  change 995/1000*((leaf C s a - leaf C t a)*D.mass s t a n) ≤
    (leaf C s b - leaf C t b)*D.mass s t b n at he
  change 0 < (leaf C s a-leaf C t a)*D.mass s t b n at hp
  change (leaf C s a-leaf C t a)*(996/1000*D.mass s t b n) ≤
    (leaf C s a-leaf C t a)*D.mass s t a n at hm
  change 99/100*(leaf C s a-leaf C t a)*D.mass s t b n ≤ _
  linarith only [he,hp,hm]

include D in
theorem holonomy (H : SplitBound C) (s t : Code) (a b : I) (h : leaf C t a < leaf C s a) :
    99/100*(leaf C s a-leaf C t a) ≤ leaf C s b-leaf C t b ∧
    leaf C s b-leaf C t b ≤ 1011/1000*(leaf C s a-leaf C t a) := by
  have hl := D.lower H s t a b h
  exact ⟨hl,by linarith [D.lower H s t b a (by linarith)]⟩

end Field

end LinkedHorseshoe.Flex
