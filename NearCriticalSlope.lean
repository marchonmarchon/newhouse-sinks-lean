import NearCriticalHorseshoe
import RelativeSlope

/-! Domination for all induced tent branches. Unlike the first horseshoe,
the expansion depends on the symbol. Uniform budgets permit backward
induction even with arbitrarily long mixed-symbol prefixes. -/
noncomputable section
namespace NearCriticalHorseshoe
open RelativeSlope TentSurvivor

def rate (j : ℕ) : ℝ := 2 / r j

theorem rate_ge_two (j : ℕ) : 2 ≤ rate j := by
  unfold rate
  apply (le_div_iff₀ (r_pos j)).mpr
  linarith [r_le_one j]

def expansion (p : ℝ) : ℝ := p-7/16
def growth (p : ℝ) : ℝ := p+7/16
def speed : ℝ := 7/16

theorem domination (p : ℝ) (hp : 2 ≤ p) :
    0 < expansion p ∧ 0 ≤ growth p ∧ speed*growth p+1/3 ≤ expansion p := by
  unfold expansion growth speed
  exact ⟨by linarith,by linarith,by linarith⟩

theorem ratio_margin (p : ℝ) (hp : 2 ≤ p) :
    speed*growth p / expansion p ≤ 7/10 := by
  apply (div_le_iff₀ (domination p hp).1).mpr
  unfold expansion growth speed
  linarith

/-- Exact forward affine rate, valid for either ordering of the inputs. -/
theorem inv_secant (j : ℕ) (x y : ℝ) :
    |inv j x-inv j y| = rate j*|x-y| := by
  rw [show inv j x-inv j y = -(rate j)*(x-y) by unfold inv rate; ring,
    abs_mul,abs_neg,abs_of_nonneg (by linarith [rate_ge_two j] : 0 ≤ rate j)]

section Model
variable (N : ℕ) [Fact (1 ≤ N)] {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
variable (M : Model N A)

/-- Vertical secants are deduced from the actual induced return model. -/
theorem induced_secants (j : Symbol N) (x : A) (y z : J N) :
    dist (M.stable j (x,y)) (M.stable j (x,z)) ≤ (1/4)*dist y z ∧
    |inv j.val y.val+M.error j (x,y)-(inv j.val z.val+M.error j (x,z))| ≤
      (rate j.val+1/4)*dist y z := by
  have h₁ := (M.stableLip j).dist_le_mul (x,y) (x,z)
  have h₂ := (M.errorLip j).dist_le_mul (x,y) (x,z)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h₁ h₂
  rw [Real.dist_eq] at h₂
  norm_num at h₁ h₂
  refine ⟨h₁,?_⟩
  rw [show inv j.val y.val+M.error j (x,y)-(inv j.val z.val+M.error j (x,z)) =
      (inv j.val y.val-inv j.val z.val)+(M.error j (x,y)-M.error j (x,z)) by ring]
  have h := abs_add_le (inv j.val y.val-inv j.val z.val) (M.error j (x,y)-M.error j (x,z))
  rw [inv_secant] at h
  have hd : |y.val-z.val| = dist y z := (Real.dist_eq y.val z.val).symm
  rw [hd] at h
  exact h.trans (by linarith)

end Model

section Jets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative domination at one common induced symbol. Each error
partial has norm ≤1/4 in the adapted chart. Uniform second derivatives
and the alignment of the image bases are explicit premises. -/
theorem induced_slope_step
    (AXa AXb : E →L[ℝ] E) (AYa AYb : E)
    (BXa BXb sa sb pa pb pCommon : Covector E) (BYa BYb p d H D : ℝ)
    (hp : 2 ≤ p) (hd : 0 ≤ d) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hchainA : ∀ v, BXa v+BYa*sa v = pa (AXa v+sa v • AYa))
    (hchainB : ∀ v, BXb v+BYb*sb v = pb (AXb v+sb v • AYb))
    (hAXa : ‖AXa‖ ≤ 1/4) (hAYa : ‖AYa‖ ≤ 1/4) (hAYb : ‖AYb‖ ≤ 1/4)
    (hBYb : p-1/4 ≤ |BYb|) (hsa : ‖sa‖ ≤ 3/4) (hpb : ‖pb‖ ≤ 3/4)
    (hAX : ‖AXb-AXa‖ ≤ D*d) (hAY : ‖AYb-AYa‖ ≤ D*d)
    (hBX : ‖BXb-BXa‖ ≤ D*d) (hBY : |BYb-BYa| ≤ D*d)
    (hcurv : ‖pb-pCommon‖ ≤ H*((1/4)*d)) :
    expansion p*‖sb-sa‖ ≤ speed*‖pCommon-pa‖+(49/16*D+7/64*H)*d := by
  have hden := transverse_expansion pb AYb BYb (p-1/4) (1/4) (3/4) hBYb hAYb hpb
  have hden' : expansion p ≤ |BYb-pb AYb| := by
    unfold expansion; linarith only [hden]
  have hvel : ∀ v, ‖AXa v+sa v • AYa‖ ≤ speed*‖v‖ := by
    intro v
    have hv := tangent_speed AXa AYa sa (1/4) (1/4) (3/4) hAXa hAYa hsa v
    unfold speed
    linarith only [hv]
  have hs := slope_step AXa AXb AYa AYb BXa BXb sa sb pa pb BYa BYb d
    (expansion p) speed (3/4) (3/4) D hd (domination p hp).1
    (by norm_num [speed]) (by norm_num) (by norm_num) hD hchainA hchainB hden' hvel
    hpb hsa hAX hAY hBX hBY
  have hs' : expansion p*‖sb-sa‖ ≤ speed*‖pb-pa‖+(49/16*D)*d := by
    nlinarith only [hs]
  have hh := aligned_step sa sb pa pb pCommon (expansion p) speed (49/16*D) H (1/4) d
    (by norm_num [speed]) hH (by norm_num) hd hs' hcurv
  unfold speed at hh ⊢
  nlinarith only [hh]
end Jets

/-- The actual next-gap estimate includes the shift of the stable base. -/
theorem induced_gap_step (p d dy correction dx : ℝ) (hp : 2 ≤ p) (hd : 0 ≤ d)
    (hx : |dx| ≤ (1/4)*d) (hy : |dy| ≤ (p+1/4)*d)
    (hc : |correction| ≤ (3/4)*|dx|) :
    |dy+correction| ≤ growth p*d := by
  have h := future_gap_bound d dx dy correction (1/4) (p+1/4) (3/4)
    hd (by norm_num) (by linarith) (by norm_num) hx hy hc
  unfold growth
  nlinarith only [h]

/-- Variable-rate recurrence, independent of the prefix length or of
which branch occurs at each index. -/
theorem variable_backward (p d u : ℕ → ℝ) (n : ℕ) (C L : ℝ)
    (hp : ∀ i, 2 ≤ p i) (hd : ∀ i, 0 ≤ d i) (hL : 0 ≤ L) (hC : C ≤ L/3)
    (hgap : ∀ i < n, d (i+1) ≤ growth (p i)*d i)
    (hstep : ∀ i < n, expansion (p i)*u i ≤ speed*u (i+1)+C*d i)
    (ht : u n ≤ L*d n) : u 0 ≤ L*d 0 := by
  have hb : ∀ j ≤ n, u (n-j) ≤ L*d (n-j) := by
    intro j
    induction j with
    | zero => intro _; simpa using ht
    | succ j ih =>
      intro hj
      let i := n-(j+1)
      have hi : i < n := by dsimp [i]; omega
      have he : i+1 = n-j := by dsimp [i]; omega
      have hnext : u (i+1) ≤ L*d (i+1) := by
        rw [he]; exact ih (by omega)
      have hv : 0 ≤ speed := by norm_num [speed]
      have h₁ := mul_le_mul_of_nonneg_left hnext hv
      have h₂ := mul_le_mul_of_nonneg_left (hgap i hi) (mul_nonneg hv hL)
      have h₃ := mul_le_mul_of_nonneg_right (domination (p i) (hp i)).2.2 hL
      have h₄ : speed*growth (p i)*L+C ≤ expansion (p i)*L := by
        nlinarith only [h₃,hC]
      have h₅ := mul_le_mul_of_nonneg_right h₄ (hd i)
      have h₆ := hstep i hi
      have hfinal : expansion (p i)*u i ≤ expansion (p i)*(L*d i) := by
        nlinarith only [h₁,h₂,h₅,h₆]
      exact le_of_mul_le_mul_left hfinal (domination (p i) (hp i)).1
  simpa using hb n le_rfl

/-- A finite first differing symbol supplies the terminal derivative
budget. The constant depends on the chosen survivor depth N via δ, but
not on the length of a common itinerary. -/
theorem near_critical_relative (p d u : ℕ → ℝ) (n : ℕ) (C δ : ℝ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hp : ∀ i, 2 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (hgap : ∀ i < n, d (i+1) ≤ growth (p i)*d i)
    (hstep : ∀ i < n, expansion (p i)*u i ≤ speed*u (i+1)+C*d i)
    (htermGap : 6*δ ≤ d n) (htermSlope : u n ≤ 3/2) :
    u 0 ≤ (3*C+1/(4*δ))*d 0 := by
  let L := 3*C+1/(4*δ)
  have hpos : 0 < 1/(4*δ) := by positivity
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hbudget : C ≤ L/3 := by dsimp [L]; linarith
  have hfrac : (1/(4*δ))*(6*δ) = (3/2 : ℝ) := by
    field_simp [ne_of_gt hδ] <;> ring
  have hsmall : 1/(4*δ) ≤ L := by dsimp [L]; linarith
  have hterm : u n ≤ L*d n := by
    calc
      _ ≤ 3/2 := htermSlope
      _ = (1/(4*δ))*(6*δ) := hfrac.symm
      _ ≤ L*(6*δ) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ L*d n := mul_le_mul_of_nonneg_left htermGap hL
  exact variable_backward p d u n C L hp hd hL hbudget hgap hstep hterm

/-- Sharper terminal estimate, allowing the slope and derivative error
budgets to tend to zero with the perturbation for each fixed N. -/
theorem small_relative_budget (p d u : ℕ → ℝ) (n : ℕ) (C δ K : ℝ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : ∀ i, 2 ≤ p i) (hd : ∀ i, 0 ≤ d i)
    (hgap : ∀ i < n, d (i+1) ≤ growth (p i)*d i)
    (hstep : ∀ i < n, expansion (p i)*u i ≤ speed*u (i+1)+C*d i)
    (htermGap : 6*δ ≤ d n) (htermSlope : u n ≤ 2*K) :
    u 0 ≤ (3*C+K/(3*δ))*d 0 := by
  let L := 3*C+K/(3*δ)
  have hpos : 0 ≤ K/(3*δ) := by positivity
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hbudget : C ≤ L/3 := by dsimp [L]; linarith
  have hfrac : (K/(3*δ))*(6*δ) = 2*K := by
    field_simp [ne_of_gt hδ] <;> ring
  have hsmall : K/(3*δ) ≤ L := by dsimp [L]; linarith
  have hterm : u n ≤ L*d n := by
    calc
      _ ≤ 2*K := htermSlope
      _ = (K/(3*δ))*(6*δ) := hfrac.symm
      _ ≤ L*(6*δ) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ L*d n := mul_le_mul_of_nonneg_left htermGap hL
  exact variable_backward p d u n C L hp hd hL hbudget hgap hstep hterm

section LeafBridge

/-- This version is independent of the size of the finite alphabet. -/
theorem first_difference {S : Type*} (s t : ℕ → S) (hne : s ≠ t) :
    ∃ n, s n ≠ t n ∧ ∀ i < n, s i = t i := by
  classical
  have h : ∃ n, s n ≠ t n := by
    by_contra! hh
    exact hne (funext hh)
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => by
    by_contra hn
    exact (not_le_of_gt hi) (Nat.find_min' h hn)⟩

end LeafBridge

section GeneralLeafBridge
variable (N : ℕ) [Fact (1 ≤ N)] {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
variable (M : Model N A)

/-- Apply the variable-rate induction to the genuine near-critical
coded leaves. `slope` represents their derivatives in an adapted
ambient normed chart. Smooth extension and the aligned derivative
recurrence remain premises; the terminal separation is proved. -/
theorem actual_induced_relative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s t : ℕ → Symbol N) (hst : s ≠ t) (base : ℕ → A)
    (slope : (ℕ → Symbol N) → A → Covector E) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hsl : ∀ w x, ‖slope w x‖ ≤ K)
    (hgap : ∀ i, s i = t i →
      |(M.cross.stableLeaf (fun k => s (i+1+k)) (base (i+1))).val-
        (M.cross.stableLeaf (fun k => t (i+1+k)) (base (i+1))).val| ≤
      growth (rate (s i).val)*|(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|)
    (hstep : ∀ i, s i = t i →
      expansion (rate (s i).val)*‖slope (fun k => s (i+k)) (base i)-slope (fun k => t (i+k)) (base i)‖ ≤
      speed*‖slope (fun k => s (i+1+k)) (base (i+1))-slope (fun k => t (i+1+k)) (base (i+1))‖+
      C*|(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|) :
    ‖slope s (base 0)-slope t (base 0)‖ ≤
      (3*C+K/(3*padding N))*|(M.cross.stableLeaf s (base 0)).val-(M.cross.stableLeaf t (base 0)).val| := by
  obtain ⟨n,hn,he⟩ := first_difference s t hst
  let d (i : ℕ) := |(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|
  let u (i : ℕ) := ‖slope (fun k => s (i+k)) (base i)-slope (fun k => t (i+k)) (base i)‖
  have hd : 6*padding N ≤ d n := by
    apply M.leaf_separation
    simpa only [Nat.add_zero] using hn
  have hu : u n ≤ 2*K := by
    dsimp [u]
    exact (norm_sub_le _ _).trans (by linarith only [hsl (fun k => s (n+k)) (base n),hsl (fun k => t (n+k)) (base n)])
  have h := small_relative_budget (fun i => rate (s i).val) d u n C (padding N) K
    (padding_pos N (Fact.out : 1 ≤ N)) hC hK (fun i => rate_ge_two _) (fun i => abs_nonneg _)
    (fun i hi => hgap i (he i hi)) (fun i hi => hstep i (he i hi)) hd hu
  simpa only [d,u,Nat.zero_add] using h
end GeneralLeafBridge

end NearCriticalHorseshoe
