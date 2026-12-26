import FlexSlopes
import FlexProduct
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! Uniform control of secant expansion both along and across cylinders. -/
variable {C : System}
lemma width (a b : I) : dist a b ≤ 2 := by
  change |a.val-b.val| ≤ 2
  exact abs_le.mpr ⟨by linarith [a.property.1,b.property.2],by linarith [a.property.2,b.property.1]⟩

lemma common {s t : Code} (h : (C.k : ℝ) ≤ 1/2) (a : I)
    {n : ℕ} (hag : ∀ i < n, s i = t i) (k i : ℕ) (hi : i+k ≤ n) :
    dist (C.forwardCode s a i) (C.forwardCode t a i) ≤ 2*(1/2:ℝ)^k := by
  induction k generalizing i with
  | zero =>
    rw [Prod.dist_eq,pow_zero,mul_one]
    exact max_le (width _ _) (width _ _)
  | succ k ih =>
    have aux (j : ℕ) (hj : j+k+1 ≤ n) :
        dist (mixed C s a j) (mixed C t a j) ≤ 2*(1/2:ℝ)^k :=
      mixed_dist (ih j (by omega)) (ih (j+1) (by omega))
    have step (j : ℕ) (hj : j+k+1 ≤ n) :
        (C.k:ℝ) * dist (mixed C s a j) (mixed C t a j) ≤ 2*(1/2:ℝ)^(k+1) := by
      rw [pow_succ,mul_comm _ (1/2:ℝ),← mul_assoc]
      exact (mul_le_mul h (aux j hj) dist_nonneg (by norm_num)).trans (by linarith)
    rw [Prod.dist_eq]
    apply max_le
    · cases i with
      | zero => rw [C.forward_initial,C.forward_initial,dist_self]; positivity
      | succ i =>
        rw [(C.forward_equations s a i).1,(C.forward_equations t a i).1,hag i (by omega)]
        exact ((C.stableLip _).dist_le_mul _ _).trans (step i (by omega))
    · rw [(C.forward_equations s a i).2,(C.forward_equations t a i).2,hag i (by omega)]
      exact ((C.unstableLip _).dist_le_mul _ _).trans (step i (by omega))

namespace Field
variable (D : Field C)
def path (s t : Code) (a : I) : Path where
  A i := D.M (s i) (mixed C s a i) (mixed C t a i)
  ok _ := D.near _ _ _

def mass (s t : Code) (a : I) (n : ℕ) := (D.path s t a).scale n

theorem mass_pos (s t : Code) (a : I) (n : ℕ) : 0 < D.mass s t a n := (D.path s t a).pos n

abbrev Y (C : System) (s : Code) (a : I) (i : ℕ) := (C.forwardCode s a i).2.val

theorem separation {s t : Code} (a : I) {n : ℕ} (hag : ∀ i < n, s i = t i) :
    Y C s a n - Y C t a n = (leaf C s a - leaf C t a)*D.mass s t a n ∧
    |(C.base s a n).val-(C.base t a n).val| ≤
      1/5000 * |Y C s a n-Y C t a n| := by
  let z := fun i => pt (C.forwardCode s a i) - pt (C.forwardCode t a i)
  have hz : (z 0).1 = 0 := by simp [z,pt,C.forward_initial]
  have ht := (D.path s t a).track (z := z) (fun i hi => D.shift_step s t a a (hag i hi)) hz
  have hs : (z n).2 = (z 0).2*(D.path s t a).scale n := by
    rw [ht]; simp [Path.vec,axis]
  refine ⟨hs,?_⟩
  change |(z n).1| ≤ 1/5000*|(z n).2|
  rw [ht]
  simp only [Path.vec,axis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,abs_mul]
  have H := mul_le_mul_of_nonneg_left (D.path s t a |>.tiny n)
    (abs_nonneg ((z 0).2*(D.path s t a).scale n))
  rw [abs_mul] at H
  linarith

theorem across (s t : Code) (a b : I) (n : ℕ) :
    996/1000 * D.mass s t a n ≤ D.mass s t b n := by
  let H := fun i : ℕ => 4*(1-(1/2:ℝ)^i)
  have hl (u : Code) (i : ℕ) : dist (mixed C u a i) (mixed C u b i) ≤ H (i+1)-H i := by
    have hle (j : ℕ) (hj : i ≤ j) :
        dist (C.forwardCode u a j) (C.forwardCode u b j) ≤ H (i+1)-H i := by
      refine (C.forward_decay u a b i j hj).trans ?_
      have hp := pow_le_pow_left₀ C.k.coe_nonneg D.sm i
      have h := mul_le_mul hp (width a b) dist_nonneg (by positivity)
      unfold H
      rw [pow_succ]
      linarith
    exact mixed_dist (hle i le_rfl) (hle _ (by omega))
  have hp := (D.path s t a).compare (D.path s t b) H (n := n) (by norm_num [H])
    (fun i _ => (D.lip _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (hl s i) (hl t i)) (by norm_num)))
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_right _ (D.mass_pos _ _ _ _).le
  unfold H
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]

theorem along (s t u v : Code) (a : I) (w : List Bool) :
    996/1000 * D.mass (push w s) (push w t) a w.length ≤
      D.mass (push w u) (push w v) a w.length := by
  let n := w.length
  let H := fun i : ℕ => 4*((1/2:ℝ)^(n-i)-(1/2:ℝ)^n)
  have hl (s t : Code) (i : ℕ) (hi : i < n) :
      dist (mixed C (push w s) a i) (mixed C (push w t) a i) ≤ H (i+1)-H i := by
    have hle (j : ℕ) (hj : j ≤ i+1) :
        dist (C.forwardCode (push w s) a j) (C.forwardCode (push w t) a j) ≤ H (i+1)-H i := by
      refine (common D.sm a (push_agree w s t) (n-(i+1)) j (by change _ ≤ n; omega)).trans ?_
      unfold H
      rw [show n-i=n-(i+1)+1 by omega,pow_succ]
      linarith
    exact mixed_dist (hle i (by omega)) (hle _ le_rfl)
  have hp := (D.path (push w s) (push w t) a).compare (D.path (push w u) (push w v) a)
    H (n := n) (by norm_num [H]) (by
      intro i hi
      simp only [path,push_agree w s u i hi]
      exact (D.lip _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (max_le (hl s u i hi) (hl t v i hi)) (by norm_num)))
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_right _ (D.mass_pos _ _ _ _).le
  unfold H
  rw [Nat.sub_self,pow_zero]
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
end Field

end LinkedHorseshoe.Flex
