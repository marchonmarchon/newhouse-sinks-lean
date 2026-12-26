import FlexCone
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! The inverse horizontal cone estimate applies to secants and tangent vectors. -/
lemma horizontal {A : Op} (h : near A) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (z : Plane) (hz : |(A z).2| ≤ q * |(A z).1|) :
    |z.2| ≤ (1/10000+q/4)*|z.1| ∧ ‖A z‖ ≤ 41/100 * ‖z‖ := by
  obtain ⟨hx,hy,_⟩ := coord h z
  have hy' := hz.trans (mul_le_of_le_one_left (abs_nonneg _) hq')
  have hnorm : ‖z‖ = |z.1| := by
    by_cases hle : |z.2| ≤ |z.1|
    · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_left hle]
    have he : ‖z‖ = |z.2| := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_right (le_of_not_ge hle)]
    exfalso
    linarith [abs_nonneg z.1]
  rw [hnorm] at hx hy
  have hxx : |(A z).1| ≤ 41/100 * |z.1| := by linarith [abs_nonneg z.1]
  refine ⟨?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hxx hq,mul_nonneg hq (abs_nonneg z.1),abs_nonneg z.1]
  · rw [hnorm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_left hy']
    exact hxx

lemma horizontal_long {z : ℕ → Plane} {A : ℕ → Op} {n : ℕ}
    (h : ∀ i < n, near (A i)) (he : ∀ i < n, z (i+1) = A i (z i))
    (hl : |(z n).2| ≤ |(z n).1|) :
    |(z 0).2| ≤ (1/5000+(1/4:ℝ)^n)*|(z 0).1| ∧
    ‖z n‖ ≤ (41/100:ℝ)^n * ‖z 0‖ := by
  have aux (k : ℕ) (i : ℕ) (hk : i+k=n) :
      |(z i).2| ≤ min 1 (1/5000+(1/4:ℝ)^k)*|(z i).1| ∧
      ‖z n‖ ≤ (41/100:ℝ)^k * ‖z i‖ := by
    induction k generalizing i with
    | zero =>
      simp only [Nat.add_zero] at hk
      subst i
      norm_num
      exact hl
    | succ k ih =>
      have hlt : i < n := by omega
      obtain ⟨hp,ht⟩ := ih (i+1) (by omega)
      rw [he i hlt] at hp ht
      obtain ⟨hr,hs⟩ := horizontal (h i hlt) (by positivity) (min_le_left _ _) (z i) hp
      refine ⟨hr.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),ht.trans ?_⟩
      · rw [pow_succ]
        apply le_min
        · linarith [min_le_left 1 (1/5000+(1/4:ℝ)^k)]
        · linarith [min_le_right 1 (1/5000+(1/4:ℝ)^k)]
      · rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  have H := aux n 0 (by omega)
  exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)),H.2⟩

namespace Field
variable {C : System} (D : Field C)
theorem shift_step (s t : Code) (a b : I) {i : ℕ} (hi : s i = t i) :
    pt (C.forwardCode s a (i+1)) - pt (C.forwardCode t b (i+1)) =
      D.M (s i) (mixed C s a i) (mixed C t b i)
        (pt (C.forwardCode s a i) - pt (C.forwardCode t b i)) := by
  rw [← in_mixed C s a i,← in_mixed C t b i,← hi,D.move,out_mixed,hi,out_mixed]

include D in
theorem leaf_slope (s : Code) (a b : I) :
    |leaf C s a - leaf C s b| ≤ 1/5000 * |a.val-b.val| := by
  let z := fun i => pt (C.forwardCode s a i) - pt (C.forwardCode s b i)
  have h (n : ℕ) : |(z n).2| ≤ |(z n).1| := by
    have he := (C.stableLeaf_lip (dropWord s n)).dist_le_mul (C.base s a n) (C.base s b n)
    rw [C.leaf_tail,C.leaf_tail] at he
    exact he.trans (mul_le_of_le_one_left dist_nonneg (by exact_mod_cast C.strict.le))
  have hz : z 0 = (a.val-b.val,leaf C s a-leaf C s b) :=
    Prod.ext (by simp [z,pt,C.forward_initial]) rfl
  have hs (n : ℕ) := (horizontal_long (A := fun i =>
    D.M (s i) (mixed C s a i) (mixed C s b i)) (fun i _ => D.near _ _ _)
    (fun i _ => D.shift_step s s a b rfl) (h n)).1
  simp only [hz] at hs
  have hc := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
    (by norm_num)).const_add (1/5000:ℝ)).mul_const |a.val-b.val|
  rw [add_zero] at hc
  exact ge_of_tendsto hc (Eventually.of_forall hs)
end Field

end LinkedHorseshoe.Flex
