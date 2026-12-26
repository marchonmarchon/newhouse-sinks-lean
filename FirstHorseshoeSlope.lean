import RelativeSlope
import OneSidedLeaves

/-! Explicit domination margins for the large-parameter quadratic
horseshoe of ReturnHorseshoe. The leaf slope bound is sharpened to 1/4.
The differentiable graph-invariance equations, Hessian bounds and
alignment of the future leaf slopes are still analytic premises. -/
noncomputable section
namespace ReturnHorseshoe
namespace Model
open Set
variable (M : Model)

/-- The actual inverse branch has a stronger localization than the
interval used for the intermediate-value construction. -/
theorem root_tight (s : Bool) (p : Box) :
    M.root s p ∈ Icc (3/4 : ℝ) (6/5) := by
  let t := M.root s p
  have ht : t ∈ Icc (1/2 : ℝ) (3/2) := M.root_mem s p
  have he : M.A*(1-t^2) + M.b*p.1.1.val + M.e₃ (branchArg s p t) = p.2.val := M.root_eq s p
  have hb : |M.b*p.1.1.val| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ (1/2 : ℝ)*2 := mul_le_mul M.bsmall (abs_le.mpr p.1.1.property) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have herr : |M.e₃ (branchArg s p t)| ≤ 1/4 := by
    rw [branchArg_eq s p t ht]
    exact M.s₃ (p.1,signedPoint s t ht)
  have hp : |p.2.val| ≤ 2 := abs_le.mpr p.2.property
  have hA : 0 ≤ M.A := by linarith [M.large]
  have hz : |M.A*(1-t^2)| ≤ 13/4 := by
    have hz' : M.A*(1-t^2) = p.2.val-M.b*p.1.1.val-M.e₃ (branchArg s p t) := by linarith only [he]
    rw [hz']
    exact (abs_sub _ _).trans (by linarith [(abs_sub p.2.val (M.b*p.1.1.val))])
  rw [abs_mul,abs_of_nonneg hA] at hz
  have h8 := mul_le_mul_of_nonneg_right M.large (abs_nonneg (1-t^2))
  have hsq : |1-t^2| ≤ 13/32 := by linarith
  have hsq' := abs_le.mp hsq
  have ht0 : 0 ≤ t := by linarith [ht.1]
  change (3/4 : ℝ) ≤ t ∧ t ≤ 6/5
  constructor
  · by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg (by norm_num : (0:ℝ) ≤ 3/4) ht0)
    nlinarith only [hprod,hsq'.2]
  · by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg ht0 (by norm_num : (0:ℝ) ≤ 6/5))
    nlinarith only [hprod,hsq'.1]

theorem inverse_lip_quarter (s : Bool) : LipschitzWith (1/4 : NNReal) (M.inverse s) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := M.root_lip s p q _ _ (M.root_mem s p) (M.root_mem s q) (M.root_eq s p) (M.root_eq s q)
  change dist (sign s*M.root s p) (sign s*M.root s q) ≤ _
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_sign,one_mul]
  simpa using h

/-- The boundary leaf inherits the sharper inverse-branch contraction,
not the weaker maximum of the two cross-form Lipschitz constants. -/
theorem stableLeaf_lip_quarter (s : ℕ → Bool) :
    LipschitzWith (1/4 : NNReal) (M.cross.stableLeaf s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let z := M.cross.forwardCode s a
  let w := M.cross.forwardCode s b
  change dist (z 0).2 (w 0).2 ≤ _
  rw [(M.cross.forward_equations s a 0).2,(M.cross.forward_equations s b 0).2]
  change dist (M.inverse (s 0) ((z 0).1,(z 1).2)) (M.inverse (s 0) ((w 0).1,(w 1).2)) ≤ _
  have h₀ : dist (z 0) (w 0) ≤ dist z w := BoundedContinuousFunction.dist_coe_le_dist 0
  have h₁ : dist (z 1) (w 1) ≤ dist z w := BoundedContinuousFunction.dist_coe_le_dist 1
  have hc : dist ((z 0).1,(z 1).2) ((w 0).1,(w 1).2) ≤ dist z w := by
    exact CrossHorseshoe.mixed_dist h₀ h₁
  exact ((M.inverse_lip_quarter (s 0)).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (hc.trans (M.cross.forward_nonexpansive s a b)) (by positivity))

/-- At the first differing symbol, leaves at a common base have a
separation of at least 3/2. -/
theorem inverse_opposite_gap (s t : Bool) (p q : Box) (hst : s ≠ t) :
    (3/2 : ℝ) ≤ |(M.inverse s p).val-(M.inverse t q).val| := by
  have hp := (M.root_tight s p).1
  have hq := (M.root_tight t q).1
  change 3/2 ≤ |sign s*M.root s p-sign t*M.root t q|
  cases s <;> cases t
  · exact (hst rfl).elim
  · change (3/2 : ℝ) ≤ |(-1)*M.root false p-1*M.root true q|
    rw [neg_one_mul,one_mul]
    rw [abs_of_nonpos (by linarith : -M.root false p-M.root true q ≤ 0)]
    linarith
  · change (3/2 : ℝ) ≤ |1*M.root true p-(-1)*M.root false q|
    rw [one_mul,neg_one_mul]
    rw [abs_of_nonneg (by linarith : M.root true p- -M.root false q ≥ 0)]
    linarith
  · exact (hst rfl).elim

/-- Actual one-sided leaves with differing first symbols have a uniform
vertical separation, regardless of their tails or stable base. -/
theorem leaf_opposite_gap (s t : ℕ → Bool) (a b : S) (hst : s 0 ≠ t 0) :
    (3/2 : ℝ) ≤ |(M.cross.stableLeaf s a).val-(M.cross.stableLeaf t b).val| := by
  change (3/2 : ℝ) ≤ |(M.cross.forwardCode s a 0).2.val-(M.cross.forwardCode t b 0).2.val|
  rw [(M.cross.forward_equations s a 0).2,(M.cross.forward_equations t b 0).2]
  exact M.inverse_opposite_gap _ _ _ _ hst

/-- Vertical secants of the actual polynomial-plus-error map, for any
two points at a common stable base and in the sharpened strip region. -/
theorem normal_form_secants (x : ℝ × ℝ) (y z : ℝ)
    (hy : |y| ≤ 6/5) (hz : |z| ≤ 6/5) :
    dist (M.step (x,y)).1 (M.step (x,z)).1 ≤ (5/4)*|y-z| ∧
    |(M.step (x,y)).2-(M.step (x,z)).2| ≤ ((12/5)*M.A+1/4)*|y-z| := by
  have hd : dist ((x,y) : Ambient) (x,z) = |y-z| := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
  have h₁ := M.l₁.dist_le_mul (x,y) (x,z)
  have h₂ := M.l₂.dist_le_mul (x,y) (x,z)
  have h₃ := M.l₃.dist_le_mul (x,y) (x,z)
  rw [Real.dist_eq,hd] at h₁ h₂ h₃
  have h₁' : |M.e₁ (x,y)-M.e₁ (x,z)| ≤ (1/4)*|y-z| := by simpa using h₁
  have h₂' : |M.e₂ (x,y)-M.e₂ (x,z)| ≤ (1/4)*|y-z| := by simpa using h₂
  have h₃' : |M.e₃ (x,y)-M.e₃ (x,z)| ≤ (1/4)*|y-z| := by simpa using h₃
  have hA : 0 ≤ M.A := by linarith [M.large]
  have hs : |y+z| ≤ 12/5 := (abs_add_le _ _).trans (by linarith)
  have hquad : |M.A*(z^2-y^2)| ≤ ((12/5)*M.A)*|y-z| := by
    rw [show z^2-y^2=-(y-z)*(y+z) by ring,abs_mul,abs_of_nonneg hA,abs_mul,abs_neg]
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hA (abs_nonneg (y-z)))
    nlinarith only [hh]
  constructor
  · change dist (y+M.e₁ (x,y),M.e₂ (x,y)) (z+M.e₁ (x,z),M.e₂ (x,z)) ≤ _
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    apply max_le
    · rw [show y+M.e₁ (x,y)-(z+M.e₁ (x,z))=(y-z)+(M.e₁ (x,y)-M.e₁ (x,z)) by ring]
      exact (abs_add_le _ _).trans (by linarith only [h₁'])
    · linarith only [h₂',abs_nonneg (y-z)]
  · change |M.A*(1-y^2)+M.b*x.1+M.e₃ (x,y)-(M.A*(1-z^2)+M.b*x.1+M.e₃ (x,z))| ≤ _
    rw [show M.A*(1-y^2)+M.b*x.1+M.e₃ (x,y)-(M.A*(1-z^2)+M.b*x.1+M.e₃ (x,z))=
      M.A*(z^2-y^2)+(M.e₃ (x,y)-M.e₃ (x,z)) by ring]
    exact (abs_add_le _ _).trans (by nlinarith only [hquad,h₃'])

end Model
export Model (root_tight inverse_lip_quarter stableLeaf_lip_quarter inverse_opposite_gap
  leaf_opposite_gap normal_form_secants)
end ReturnHorseshoe

namespace FirstHorseshoeSlope
open scoped ReturnHorseshoe
open RelativeSlope

/-- Explicit domination constants for A≥8. The derivative bounds arise
from the normal form A(x,y)=(y,0)+e_s and B(x,y)=A(1-y²)+bx+e_u,
with error derivative norm at most 1/4, graph slope at most 1/4,
and 3/4≤|y|≤6/5. -/
def expansion (a : ℝ) : ℝ := (3/2)*a-9/16
def gapGrowth (a : ℝ) : ℝ := (12/5)*a+9/16
def speed : ℝ := 9/16

theorem domination (a : ℝ) (ha : 8 ≤ a) :
    0 < expansion a ∧ 0 ≤ gapGrowth a ∧
    speed*gapGrowth a+1/4 ≤ expansion a := by
  unfold expansion gapGrowth speed
  constructor
  · linarith
  constructor <;> linarith

theorem ratio_margin (a : ℝ) (ha : 8 ≤ a) :
    speed*gapGrowth a / expansion a ≤ 49/50 := by
  apply (div_le_iff₀ (domination a ha).1).mpr
  unfold expansion gapGrowth speed
  linarith

section Jets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a pair of points on a common branch, use the actual normal-form
partial derivative bounds to derive a one-step relative slope recurrence.
pCommon is the derivative of the second future leaf evaluated at the
first future base; the curvature/vertical displacement premise aligns it
with pb. No assumption about the distance of the original leaf labels. -/
theorem return_slope_step
    (AXa AXb : E →L[ℝ] E) (AYa AYb : E)
    (BXa BXb sa sb pa pb pCommon : Covector E) (BYa BYb a d H D : ℝ)
    (ha : 8 ≤ a) (hd : 0 ≤ d) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hchainA : ∀ v, BXa v + BYa*sa v = pa (AXa v+sa v • AYa))
    (hchainB : ∀ v, BXb v + BYb*sb v = pb (AXb v+sb v • AYb))
    (hAXa : ‖AXa‖ ≤ 1/4) (hAYa : ‖AYa‖ ≤ 5/4) (hAYb : ‖AYb‖ ≤ 5/4)
    (hBYb : (3/2)*a-1/4 ≤ |BYb|) (hsa : ‖sa‖ ≤ 1/4) (hpb : ‖pb‖ ≤ 1/4)
    (hAX : ‖AXb-AXa‖ ≤ D*d) (hAY : ‖AYb-AYa‖ ≤ D*d)
    (hBX : ‖BXb-BXa‖ ≤ D*d) (hBY : |BYb-BYa| ≤ D*d)
    (hcurv : ‖pb-pCommon‖ ≤ H*((5/4)*d)) :
    expansion a*‖sb-sa‖ ≤ speed*‖pCommon-pa‖+(25/16*D+45/64*H)*d := by
  have hden := transverse_expansion pb AYb BYb ((3/2)*a-1/4) (5/4) (1/4) hBYb hAYb hpb
  have hden' : expansion a ≤ |BYb-pb AYb| := by
    unfold expansion; linarith only [hden]
  have hvel : ∀ v, ‖AXa v+sa v • AYa‖ ≤ speed*‖v‖ := by
    intro v
    have hv := tangent_speed AXa AYa sa (1/4) (5/4) (1/4) hAXa hAYa hsa v
    unfold speed
    linarith only [hv]
  have hs := slope_step AXa AXb AYa AYb BXa BXb sa sb pa pb BYa BYb
    d (expansion a) speed (1/4) (1/4) D hd (domination a ha).1
    (by norm_num [speed]) (by norm_num) (by norm_num) hD hchainA hchainB hden' hvel
    hpb hsa hAX hAY hBX hBY
  have hs' : expansion a*‖sb-sa‖ ≤ speed*‖pb-pa‖+(25/16*D)*d := by
    nlinarith only [hs]
  have hh := aligned_step sa sb pa pb pCommon (expansion a) speed (25/16*D) H (5/4) d
    (by norm_num [speed]) hH (by norm_num) hd hs' hcurv
  unfold speed at hh ⊢
  nlinarith only [hh]

/-- Vertical future separation bound: the first two terms are the
normal-form vertical secant bound; the last term aligns the stable base. -/
theorem return_gap_step (a d dy correction dx : ℝ) (ha : 8 ≤ a) (hd : 0 ≤ d)
    (hx : |dx| ≤ (5/4)*d) (hy : |dy| ≤ ((12/5)*a+1/4)*d)
    (hc : |correction| ≤ (1/4)*|dx|) :
    |dy+correction| ≤ gapGrowth a*d := by
  have h := future_gap_bound d dx dy correction (5/4) ((12/5)*a+1/4) (1/4)
    hd (by norm_num) (by linarith) (by norm_num) hx hy hc
  unfold gapGrowth
  nlinarith only [h]
end Jets

/-- Uniform relative slope budget. C collects the derivative variation
and the cost of aligning the future slopes at a common base. -/
theorem relative_budget (a C : ℝ) (ha : 8 ≤ a) (hC : 0 ≤ C) :
    let L := 1/3+4*C
    0 ≤ L ∧ speed*gapGrowth a*L+C ≤ expansion a*L ∧ (1/2 : ℝ) ≤ L*(3/2) := by
  dsimp
  let L : ℝ := 1/3+4*C
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hb := mul_le_mul_of_nonneg_right (domination a ha).2.2 hL
  have hsmall : C ≤ L/4 := by dsimp [L]; linarith
  refine ⟨hL,?_,?_⟩
  · change speed*gapGrowth a*L+C ≤ expansion a*L
    nlinarith only [hb,hsmall]
  · change (1/2 : ℝ) ≤ L*(3/2)
    dsimp [L]; linarith

/-- For any common itinerary prefix, the derived domination constants
bound the slope difference at its start by a fixed multiple of the
initial vertical separation, independent of prefix length. -/
theorem first_horseshoe_relative (a C : ℝ) (ha : 8 ≤ a) (hC : 0 ≤ C)
    (d u : ℕ → ℝ) (n : ℕ) (hd : ∀ i, 0 ≤ d i)
    (hgap : ∀ i < n, d (i+1) ≤ gapGrowth a*d i)
    (hstep : ∀ i < n, expansion a*u i ≤ speed*u (i+1)+C*d i)
    (htermGap : (3/2 : ℝ) ≤ d n) (htermSlope : u n ≤ 1/2) :
    u 0 ≤ (1/3+4*C)*d 0 := by
  obtain ⟨hL,hbudget,hterminal⟩ := relative_budget a C ha hC
  have ht : u n ≤ (1/3+4*C)*d n :=
    htermSlope.trans (hterminal.trans (mul_le_mul_of_nonneg_left htermGap hL))
  exact backward_bound d u (expansion a) speed (gapGrowth a) C _
    (domination a ha).1 (by norm_num [speed]) (domination a ha).2.1 hL hbudget n hd hgap hstep ht

/-- The first differing symbol is a finite index; no bound on its size
or uniform discreteness of the space of leaf labels is required. -/
theorem first_differing_symbol (s t : ℕ → Bool) (hst : s ≠ t) :
    ∃ n, s n ≠ t n ∧ ∀ i < n, s i = t i := by
  classical
  have hex : ∃ n, s n ≠ t n := by
    by_contra! hh
    exact hst (funext hh)
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  intro i hi
  by_contra hn
  exact (not_le_of_gt hi) (Nat.find_min' hex hn)

/-- Bridge to the actual one-sided leaf family. `slope` denotes the
ambient derivatives of the graphs; their construction and the uniform
one-step differential recurrence remain explicit premises. The terminal
condition, in contrast, is now derived from the actual symbolic branches. -/
theorem actual_leaf_relative (M : ReturnHorseshoe.Model) (C : ℝ) (hC : 0 ≤ C)
    (s t : ℕ → Bool) (hst : s ≠ t) (base : ℕ → ReturnHorseshoe.S)
    (slope : (ℕ → Bool) → ReturnHorseshoe.S → Covector (ℝ × ℝ))
    (hsl : ∀ w x, ‖slope w x‖ ≤ 1/4)
    (hgap : ∀ i, s i = t i →
      |(M.cross.stableLeaf (fun k => s (i+1+k)) (base (i+1))).val-
        (M.cross.stableLeaf (fun k => t (i+1+k)) (base (i+1))).val| ≤
      gapGrowth M.A*|(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|)
    (hstep : ∀ i, s i = t i →
      expansion M.A*‖slope (fun k => s (i+k)) (base i)-slope (fun k => t (i+k)) (base i)‖ ≤
      speed*‖slope (fun k => s (i+1+k)) (base (i+1))-slope (fun k => t (i+1+k)) (base (i+1))‖+
      C*|(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|) :
    ‖slope s (base 0)-slope t (base 0)‖ ≤
      (1/3+4*C)*|(M.cross.stableLeaf s (base 0)).val-(M.cross.stableLeaf t (base 0)).val| := by
  obtain ⟨n,hne,he⟩ := first_differing_symbol s t hst
  let d (i : ℕ) := |(M.cross.stableLeaf (fun k => s (i+k)) (base i)).val-
        (M.cross.stableLeaf (fun k => t (i+k)) (base i)).val|
  let u (i : ℕ) := ‖slope (fun k => s (i+k)) (base i)-slope (fun k => t (i+k)) (base i)‖
  have hd : (3/2 : ℝ) ≤ d n := by
    apply M.leaf_opposite_gap
    simpa only [Nat.add_zero] using hne
  have hu : u n ≤ 1/2 := by
    dsimp [u]
    exact (norm_sub_le _ _).trans (by linarith only [hsl (fun k => s (n+k)) (base n),hsl (fun k => t (n+k)) (base n)])
  have h := first_horseshoe_relative M.A C M.large hC d u n
    (fun i => abs_nonneg _) (fun i hi => hgap i (he i hi)) (fun i hi => hstep i (he i hi)) hd hu
  simpa only [d,u,Nat.zero_add] using h

end FirstHorseshoeSlope
