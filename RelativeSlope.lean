import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section

/-! A quantitative backward graph-transform estimate. The base space may
have arbitrary finite dimension (in particular the two stable coordinates
of a three-dimensional return map). The scalar unstable coordinate is
essential. Derivative identities and bounds are explicit hypotheses. -/
namespace RelativeSlope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

/-- The exact differentiated graph invariance identity at two points with
common base. Here AX and AY are the two partial derivatives of the stable
component, BX and BY those of the unstable component. -/
theorem slope_identity
    (AXa AXb : E →L[ℝ] E) (AYa AYb : E)
    (BXa BXb sa sb pa pb : Covector E) (BYa BYb : ℝ)
    (ha : ∀ v, BXa v + BYa * sa v = pa (AXa v + sa v • AYa))
    (hb : ∀ v, BXb v + BYb * sb v = pb (AXb v + sb v • AYb))
    (v : E) :
    (BYb - pb AYb) * (sb v - sa v) =
      (pb-pa) (AXa v + sa v • AYa) +
      pb ((AXb-AXa) v + sa v • (AYb-AYa)) -
      (BXb-BXa) v - (BYb-BYa)*sa v := by
  have h₁ := ha v
  have h₂ := hb v
  simp only [map_add, map_smul, smul_eq_mul] at h₁ h₂
  simp only [ContinuousLinearMap.sub_apply, map_add, map_sub, map_smul, smul_eq_mul]
  linear_combination h₂ - h₁

/-- Difference of the slopes, measured in the dual norm. The coefficient
of the future slope difference is the norm of the forward tangent speed
V divided by the transverse expansion m. D bounds variation of each
partial derivative per unit vertical separation d. -/
theorem slope_step
    (AXa AXb : E →L[ℝ] E) (AYa AYb : E)
    (BXa BXb sa sb pa pb : Covector E) (BYa BYb : ℝ)
    (d m V K S D : ℝ)
    (hd : 0 ≤ d) (hm : 0 < m) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (ha : ∀ v, BXa v + BYa * sa v = pa (AXa v + sa v • AYa))
    (hb : ∀ v, BXb v + BYb * sb v = pb (AXb v + sb v • AYb))
    (hden : m ≤ |BYb - pb AYb|)
    (hvel : ∀ v, ‖AXa v + sa v • AYa‖ ≤ V*‖v‖)
    (hp : ‖pb‖ ≤ K) (hs : ‖sa‖ ≤ S)
    (hAX : ‖AXb-AXa‖ ≤ D*d) (hAY : ‖AYb-AYa‖ ≤ D*d)
    (hBX : ‖BXb-BXa‖ ≤ D*d) (hBY : |BYb-BYa| ≤ D*d) :
    m*‖sb-sa‖ ≤ V*‖pb-pa‖ + (K+1)*D*(1+S)*d := by
  let R := V*‖pb-pa‖ + (K+1)*D*(1+S)*d
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbound : ‖sb-sa‖ ≤ R/m := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hR hm.le)
    intro v
    let t := ‖v‖
    have ht : 0 ≤ t := norm_nonneg _
    have hsa : |sa v| ≤ S*t := by
      rw [← Real.norm_eq_abs]
      exact (sa.le_opNorm v).trans (mul_le_mul_of_nonneg_right hs ht)
    have hfirst : |(pb-pa) (AXa v + sa v • AYa)| ≤ ‖pb-pa‖*(V*t) := by
      rw [← Real.norm_eq_abs]
      exact ((pb-pa).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hvel v) (norm_nonneg _))
    have hax : ‖(AXb-AXa) v‖ ≤ D*d*t :=
      ((AXb-AXa).le_opNorm v).trans (mul_le_mul_of_nonneg_right hAX ht)
    have hay : ‖sa v • (AYb-AYa)‖ ≤ (S*t)*(D*d) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hsa hAY (norm_nonneg _) (mul_nonneg hS ht)
    have hvv : ‖(AXb-AXa) v + sa v • (AYb-AYa)‖ ≤ D*d*t+(S*t)*(D*d) :=
      (norm_add_le _ _).trans (add_le_add hax hay)
    have hsecond : |pb ((AXb-AXa) v + sa v • (AYb-AYa))| ≤ K*(D*d*t+(S*t)*(D*d)) := by
      rw [← Real.norm_eq_abs]
      exact (pb.le_opNorm _).trans (mul_le_mul hp hvv (norm_nonneg _) hK)
    have hthird : |(BXb-BXa) v| ≤ D*d*t := by
      rw [← Real.norm_eq_abs]
      exact ((BXb-BXa).le_opNorm v).trans (mul_le_mul_of_nonneg_right hBX ht)
    have hfourth : |(BYb-BYa)*sa v| ≤ D*d*(S*t) := by
      rw [abs_mul]
      exact mul_le_mul hBY hsa (abs_nonneg _) (mul_nonneg hD hd)
    have hid := slope_identity AXa AXb AYa AYb BXa BXb sa sb pa pb BYa BYb ha hb v
    have asub (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa only [Real.norm_eq_abs] using norm_sub_le a b
    have hmul : m*|(sb-sa) v| ≤ R*t := by
      calc
        _ ≤ |BYb-pb AYb| *|(sb-sa) v| := mul_le_mul_of_nonneg_right hden (abs_nonneg _)
        _ = |(BYb-pb AYb)*(sb v-sa v)| := by rw [abs_mul,ContinuousLinearMap.sub_apply]
        _ ≤ _ := by
          rw [hid]
          calc
            |(pb-pa) (AXa v + sa v • AYa) + pb ((AXb-AXa) v + sa v • (AYb-AYa)) -
                (BXb-BXa) v - (BYb-BYa)*sa v| ≤
                |(pb-pa) (AXa v + sa v • AYa)| + |pb ((AXb-AXa) v + sa v • (AYb-AYa))| +
                  |(BXb-BXa) v| + |(BYb-BYa)*sa v| := by
                    exact (asub _ _).trans (add_le_add_left
                      ((asub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
            _ ≤ _ := by
              refine (add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth).trans ?_
              unfold R
              exact le_of_eq (by ring)
    rw [Real.norm_eq_abs]
    have hdiv : |(sb-sa) v| ≤ (R*t)/m := (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hmul)
    calc
      _ ≤ (R*t)/m := hdiv
      _ = (R/m)*‖v‖ := by dsimp [t]; ring
  have hh := (le_div_iff₀ hm).mp hbound
  simpa only [mul_comm,R] using hh

/-- Common-base future separation: evaluating a future graph at the other
image base costs at most its Lipschitz constant times base displacement. -/
theorem future_gap_bound (d dx dy e A B K : ℝ)
    (hd : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hx : |dx| ≤ A*d) (hy : |dy| ≤ B*d) (he : |e| ≤ K*|dx|) :
    |dy+e| ≤ (B+K*A)*d := by
  calc
    _ ≤ |dy|+|e| := abs_add_le _ _
    _ ≤ B*d+K*(A*d) := add_le_add hy (he.trans (mul_le_mul_of_nonneg_left hx hK))
    _ = _ := by ring

/-- The two future slopes are evaluated at different base points.
A curvature bound controls the cost of comparing them at a common base. -/
theorem aligned_step (sa sb pa pb pCommon : Covector E)
    (m V C H A d : ℝ) (hV : 0 ≤ V) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hd : 0 ≤ d)
    (hstep : m*‖sb-sa‖ ≤ V*‖pb-pa‖+C*d)
    (hcurv : ‖pb-pCommon‖ ≤ H*(A*d)) :
    m*‖sb-sa‖ ≤ V*‖pCommon-pa‖+(C+V*H*A)*d := by
  have hp : ‖pb-pa‖ ≤ ‖pCommon-pa‖ + H*(A*d) := by
    calc
      _ = ‖(pb-pCommon)+(pCommon-pa)‖ := by abel_nf
      _ ≤ ‖pb-pCommon‖+‖pCommon-pa‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hh := mul_le_mul_of_nonneg_left hp hV
  nlinarith only [hstep,hh]

/-- The actual forward tangent speed is bounded by the stable partial
operator norm plus the graph slope times the unstable partial norm. -/
theorem tangent_speed (AX : E →L[ℝ] E) (AY : E) (s : Covector E)
    (a b K : ℝ) (ha : ‖AX‖ ≤ a) (hb : ‖AY‖ ≤ b) (hK : ‖s‖ ≤ K)
    (v : E) : ‖AX v+s v • AY‖ ≤ (a+K*b)*‖v‖ := by
  have hK0 := (norm_nonneg s).trans hK
  have hv := norm_nonneg v
  have hs : |s v| ≤ K*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (s.le_opNorm v).trans (mul_le_mul_of_nonneg_right hK hv)
  have hax := (AX.le_opNorm v).trans (mul_le_mul_of_nonneg_right ha hv)
  have hay : ‖s v • AY‖ ≤ K*‖v‖*b := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hs hb (norm_nonneg _) (mul_nonneg hK0 hv)
  calc
    _ ≤ ‖AX v‖+‖s v • AY‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith only [hax,hay]

/-- Lower bound on the transverse expansion after projecting onto
the future stable graph. Works for either sign of the unstable derivative. -/
theorem transverse_expansion (p : Covector E) (AY : E) (BY b a K : ℝ)
    (hBY : b ≤ |BY|) (hAY : ‖AY‖ ≤ a) (hp : ‖p‖ ≤ K) :
    b-K*a ≤ |BY-p AY| := by
  have hK := (norm_nonneg p).trans hp
  have hpa : |p AY| ≤ K*a := by
    rw [← Real.norm_eq_abs]
    exact (p.le_opNorm AY).trans (mul_le_mul hp hAY (norm_nonneg _) hK)
  have h := abs_add_le (BY-p AY) (p AY)
  rw [sub_add_cancel] at h
  linarith

/-- A uniform relative slope bound follows by finite backward induction
from the first differing symbolic strip. The recurrence is written
without division, and permits zero separations as well. -/
theorem backward_bound (d u : ℕ → ℝ) (m V W C L : ℝ)
    (hm : 0 < m) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hbudget : V*W*L+C ≤ m*L)
    (n : ℕ) (hd : ∀ i, 0 ≤ d i)
    (hgap : ∀ i < n, d (i+1) ≤ W*d i)
    (hstep : ∀ i < n, m*u i ≤ V*u (i+1)+C*d i)
    (hterminal : u n ≤ L*d n) : u 0 ≤ L*d 0 := by
  have hback : ∀ j ≤ n, u (n-j) ≤ L*d (n-j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hterminal
    | succ j ih =>
      intro hj
      have hj' : j ≤ n := by omega
      let i := n-(j+1)
      have hi : i < n := by dsimp [i]; omega
      have he : i+1 = n-j := by dsimp [i]; omega
      have hn : u (i+1) ≤ L*d (i+1) := by rw [he]; exact ih hj'
      have h₁ := mul_le_mul_of_nonneg_left hn hV
      have h₂ := mul_le_mul_of_nonneg_left (hgap i hi) (mul_nonneg hV hL)
      have h₃ := mul_le_mul_of_nonneg_right hbudget (hd i)
      have hs := hstep i hi
      change u i ≤ L*d i
      apply (mul_le_mul_iff_right₀ hm).mp
      nlinarith only [h₁,h₂,h₃,hs]
  simpa using hback n le_rfl

/-- If the two terminal leaf slopes have norm at most K and lie in
separated strips of width gap δ, the terminal relative bound is 2K/δ. -/
theorem terminal_bound (a b : Covector E) (K δ d L : ℝ)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hL : 0 ≤ L)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hd : δ ≤ d) (h : 2*K ≤ L*δ) :
    ‖b-a‖ ≤ L*d := by
  calc
    _ ≤ ‖b‖+‖a‖ := norm_sub_le _ _
    _ ≤ 2*K := by linarith
    _ ≤ L*δ := h
    _ ≤ L*d := mul_le_mul_of_nonneg_left hd hL

end RelativeSlope
