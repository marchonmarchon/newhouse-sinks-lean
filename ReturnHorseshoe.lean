import CrossHorseshoe
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Quantitative realization of the large-parameter horseshoe from a
three-dimensional perturbed quadratic map. This is a sufficient local
normal form, not the entire bi-horseshoe theorem of GTS (1993).
The small perturbations here are globally Lipschitz; in applications the
same estimates can be localized by coordinate clamping. -/
noncomputable section
namespace ReturnHorseshoe
open Set

abbrev Q := ↥(Icc (-2 : ℝ) 2)
abbrev S := Q × Q
abbrev Ambient := (ℝ × ℝ) × ℝ
abbrev Box := S × Q

scoped instance completeQ : CompleteSpace Q :=
  (isClosed_Icc : IsClosed (Icc (-2 : ℝ) 2)).completeSpace_coe
scoped instance nonemptyQ : Nonempty Q := ⟨⟨0, by constructor <;> norm_num⟩⟩

def embed (p : Box) : Ambient := ((p.1.1.val,p.1.2.val),p.2.val)

theorem embed_dist (p q : Box) : dist (embed p) (embed q) = dist p q := by
  rfl

theorem q_diam (p q : Q) : dist p q ≤ 4 := by
  change dist p.val q.val ≤ 4
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [p.property.1,q.property.2],
    by linarith [p.property.2,q.property.1]⟩

theorem box_diam (p q : Box) : dist p q ≤ 4 := by
  simp only [Prod.dist_eq]
  exact max_le (max_le (q_diam _ _) (q_diam _ _)) (q_diam _ _)

structure Model where
  A : ℝ
  large : 8 ≤ A
  b : ℝ
  bsmall : |b| ≤ 1/2
  e₁ : Ambient → ℝ
  e₂ : Ambient → ℝ
  e₃ : Ambient → ℝ
  l₁ : LipschitzWith (1/4 : NNReal) e₁
  l₂ : LipschitzWith (1/4 : NNReal) e₂
  l₃ : LipschitzWith (1/4 : NNReal) e₃
  s₁ : ∀ p : Box, |e₁ (embed p)| ≤ 1/4
  s₂ : ∀ p : Box, |e₂ (embed p)| ≤ 1/4
  s₃ : ∀ p : Box, |e₃ (embed p)| ≤ 1/4

namespace Model
variable (M : Model)

def step (p : Ambient) : Ambient :=
  ((p.2+M.e₁ p,M.e₂ p),M.A*(1-p.2^2)+M.b*p.1.1+M.e₃ p)

def sign (s : Bool) : ℝ := if s then 1 else -1

theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]
theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]

def branchArg (s : Bool) (p : Box) (t : ℝ) : Ambient :=
  ((p.1.1.val,p.1.2.val),sign s*t)

noncomputable def signedPoint (s : Bool) (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2)) : Q :=
  ⟨sign s*t, by
    have hlo := ht.1
    have hhi := ht.2
    change -2 ≤ sign s*t ∧ sign s*t ≤ 2
    cases s <;> constructor <;> simp [sign] <;> linarith⟩

theorem branchArg_eq (s : Bool) (p : Box) (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2)) :
    branchArg s p t = embed (p.1,signedPoint s t ht) := rfl

def height (s : Bool) (p : Box) (t : ℝ) : ℝ :=
  M.A*(1-t^2)+M.b*p.1.1.val+M.e₃ (branchArg s p t)

private theorem bx_bound (p : Box) : |M.b*p.1.1.val| ≤ 1 := by
  have hx : |p.1.1.val| ≤ 2 := abs_le.mpr p.1.1.property
  rw [abs_mul]
  calc
    _ ≤ (1/2 : ℝ)*2 := mul_le_mul M.bsmall hx (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

private theorem height_error (s : Bool) (p : Box) (t : ℝ)
    (ht : t ∈ Icc (1/2 : ℝ) (3/2)) :
    |M.b*p.1.1.val+M.e₃ (branchArg s p t)| ≤ 5/4 := by
  rw [branchArg_eq s p t ht]
  exact (abs_add_le _ _).trans (by linarith [M.bx_bound p,M.s₃ (p.1,signedPoint s t ht)])

theorem height_cont (s : Bool) (p : Box) : Continuous (M.height s p) := by
  have harg : Continuous (branchArg s p) := by unfold branchArg; fun_prop
  unfold height
  exact ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
    continuous_const).add (M.l₃.continuous.comp harg)

theorem endpoint_bracket (s : Bool) (p : Box) :
    M.height s p (3/2) ≤ p.2.val ∧ p.2.val ≤ M.height s p (1/2) := by
  have h₁ := abs_le.mp (M.height_error s p (1/2) (by constructor <;> norm_num))
  have h₂ := abs_le.mp (M.height_error s p (3/2) (by constructor <;> norm_num))
  have hlo := p.2.property.1
  have hhi := p.2.property.2
  have hA := M.large
  unfold height
  constructor <;> nlinarith

theorem root_exists (s : Bool) (p : Box) :
    ∃ t ∈ Icc (1/2 : ℝ) (3/2), M.height s p t = p.2.val := by
  have h := M.endpoint_bracket s p
  have ht : p.2.val ∈ Icc (M.height s p (3/2)) (M.height s p (1/2)) := h
  exact intermediate_value_Icc' (by norm_num : (1/2 : ℝ) ≤ 3/2)
    (M.height_cont s p).continuousOn ht

private theorem branchArg_dist (s : Bool) (p q : Box) (t u : ℝ) :
    dist (branchArg s p t) (branchArg s q u) ≤ dist p q + |t-u| := by
  have hx : dist (p.1.1.val,p.1.2.val) (q.1.1.val,q.1.2.val) ≤ dist p q := by
    change dist p.1 q.1 ≤ dist p q
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist (sign s*t) (sign s*u) = |t-u| := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_sign, one_mul]
  change max (dist (p.1.1.val,p.1.2.val) (q.1.1.val,q.1.2.val))
    (dist (sign s*t) (sign s*u)) ≤ _
  rw [hy]
  exact max_le (hx.trans (le_add_of_nonneg_right (abs_nonneg _)))
    (le_add_of_nonneg_left dist_nonneg)

private theorem coord_bound_x (p q : Box) : |p.1.1.val-q.1.1.val| ≤ dist p q := by
  rw [← Real.dist_eq]
  change dist p.1.1 q.1.1 ≤ dist p q
  simp only [Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_left _ _)

private theorem coord_bound_y (p q : Box) : |p.2.val-q.2.val| ≤ dist p q := by
  rw [← Real.dist_eq]
  change dist p.2 q.2 ≤ dist p q
  rw [Prod.dist_eq]; exact le_max_right _ _

/-- The two scalar inverses are constructed, not assumed. This estimate
also proves uniqueness on each signed strip. -/
theorem root_lip (s : Bool) (p q : Box) (t u : ℝ)
    (ht : t ∈ Icc (1/2 : ℝ) (3/2)) (hu : u ∈ Icc (1/2 : ℝ) (3/2))
    (he : M.height s p t = p.2.val) (hf : M.height s q u = q.2.val) :
    |t-u| ≤ (1/4 : ℝ)*dist p q := by
  have hsum : 1 ≤ t+u := by linarith [ht.1,hu.1]
  have hA : 0 ≤ M.A := by linarith [M.large]
  have hδ := abs_nonneg (t-u)
  have h8 := mul_le_mul_of_nonneg_right M.large hδ
  have h1 := mul_le_mul_of_nonneg_right hsum hδ
  have hprod := mul_le_mul_of_nonneg_left h1 hA
  have hfactor : |M.A*(t^2-u^2)| = M.A*((t+u)*|t-u|) := by
    rw [show t^2-u^2=(t+u)*(t-u) by ring,abs_mul,abs_of_nonneg hA,abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ t+u)]
  have hdiff : M.A*(t^2-u^2) = M.b*(p.1.1.val-q.1.1.val) +
      (M.e₃ (branchArg s p t)-M.e₃ (branchArg s q u)) - (p.2.val-q.2.val) := by
    unfold height at he hf
    linarith only [he,hf]
  have hb : |M.b*(p.1.1.val-q.1.1.val)| ≤ (1/2 : ℝ)*dist p q := by
    rw [abs_mul]
    exact mul_le_mul M.bsmall (coord_bound_x p q) (abs_nonneg _) (by norm_num)
  have herr : |M.e₃ (branchArg s p t)-M.e₃ (branchArg s q u)| ≤
      (1/4 : ℝ)*(dist p q+|t-u|) := by
    rw [← Real.dist_eq]
    have h := M.l₃.dist_le_mul (branchArg s p t) (branchArg s q u)
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_left (branchArg_dist s p q t u) (by norm_num))
  have hy := coord_bound_y p q
  have htri : |M.A*(t^2-u^2)| ≤ (1/2 : ℝ)*dist p q +
      (1/4 : ℝ)*(dist p q+|t-u|)+dist p q := by
    rw [hdiff]
    calc
      _ ≤ |M.b*(p.1.1.val-q.1.1.val)+(M.e₃ (branchArg s p t)-M.e₃ (branchArg s q u))|
          + |p.2.val-q.2.val| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          (M.b*(p.1.1.val-q.1.1.val)+(M.e₃ (branchArg s p t)-M.e₃ (branchArg s q u)))
          (-(p.2.val-q.2.val))
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add hb herr)) hy
  rw [hfactor] at htri
  simp only [one_mul] at hprod
  linarith [(show 0 ≤ dist p q from dist_nonneg)]

noncomputable def root (s : Bool) (p : Box) : ℝ := Classical.choose (M.root_exists s p)
theorem root_mem (s : Bool) (p : Box) : M.root s p ∈ Icc (1/2 : ℝ) (3/2) :=
  (Classical.choose_spec (M.root_exists s p)).1
theorem root_eq (s : Bool) (p : Box) : M.height s p (M.root s p) = p.2.val :=
  (Classical.choose_spec (M.root_exists s p)).2

theorem root_unique (s : Bool) (p : Box) (t : ℝ)
    (ht : t ∈ Icc (1/2 : ℝ) (3/2)) (he : M.height s p t = p.2.val) :
    t = M.root s p := by
  have h := M.root_lip s p p t (M.root s p) ht (M.root_mem s p) he (M.root_eq s p)
  simp only [dist_self,mul_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

noncomputable def inverse (s : Bool) (p : Box) : Q := signedPoint s (M.root s p) (M.root_mem s p)

noncomputable def stableOut (s : Bool) (p : Box) : S :=
  let z := branchArg s p (M.root s p)
  (⟨z.2+M.e₁ z, by
      have hy := (M.root_mem s p).2
      have hyl := (M.root_mem s p).1
      have hr : |M.root s p| ≤ 3/2 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ M.root s p)]
        exact hy
      have hz : |z.2| ≤ 3/2 := by
        change |sign s * M.root s p| ≤ 3/2
        rw [abs_mul,abs_sign,one_mul]
        exact hr
      have h := M.s₁ (p.1,M.inverse s p)
      change |M.e₁ z| ≤ 1/4 at h
      have hsum := (abs_add_le z.2 (M.e₁ z)).trans (by linarith :
        |z.2|+|M.e₁ z| ≤ (2 : ℝ))
      exact abs_le.mp hsum⟩,
    ⟨M.e₂ z, by
      have h := M.s₂ (p.1,M.inverse s p)
      change |M.e₂ z| ≤ 1/4 at h
      have h' := abs_le.mp h
      exact ⟨by linarith [h'.1],by linarith [h'.2]⟩⟩)

theorem inverse_lip (s : Bool) : LipschitzWith (1/2 : NNReal) (M.inverse s) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := M.root_lip s p q _ _ (M.root_mem s p) (M.root_mem s q) (M.root_eq s p) (M.root_eq s q)
  change dist (sign s*M.root s p) (sign s*M.root s q) ≤ _
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_sign,one_mul]
  norm_num
  linarith [(show 0 ≤ dist p q from dist_nonneg)]

theorem actualArg_lip (s : Bool) (p q : Box) :
    dist (branchArg s p (M.root s p)) (branchArg s q (M.root s q)) ≤ dist p q := by
  have h := M.root_lip s p q _ _ (M.root_mem s p) (M.root_mem s q) (M.root_eq s p) (M.root_eq s q)
  change max (dist (p.1.1.val,p.1.2.val) (q.1.1.val,q.1.2.val))
    (dist (sign s*M.root s p) (sign s*M.root s q)) ≤ _
  apply max_le
  · change dist p.1 q.1 ≤ dist p q
    rw [Prod.dist_eq]; exact le_max_left _ _
  · rw [Real.dist_eq,← mul_sub,abs_mul,abs_sign,one_mul]
    linarith [(show 0 ≤ dist p q from dist_nonneg)]

theorem stable_lip (s : Bool) : LipschitzWith (1/2 : NNReal) (M.stableOut s) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let z := branchArg s p (M.root s p)
  let w := branchArg s q (M.root s q)
  have hzw : dist z w ≤ dist p q := M.actualArg_lip s p q
  have h₁ := M.l₁.dist_le_mul z w
  have h₂ := M.l₂.dist_le_mul z w
  rw [Real.dist_eq] at h₁ h₂
  norm_num at h₁ h₂
  have hroot := M.root_lip s p q _ _ (M.root_mem s p) (M.root_mem s q) (M.root_eq s p) (M.root_eq s q)
  have hy : |z.2-w.2| ≤ (1/4 : ℝ)*dist p q := by
    change |sign s*M.root s p-sign s*M.root s q| ≤ _
    rwa [← mul_sub,abs_mul,abs_sign,one_mul]
  change max (dist (z.2+M.e₁ z) (w.2+M.e₁ w)) (dist (M.e₂ z) (M.e₂ w)) ≤ _
  norm_num
  constructor
  · rw [Real.dist_eq,show z.2+M.e₁ z-(w.2+M.e₁ w)= (z.2-w.2)+(M.e₁ z-M.e₁ w) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [Real.dist_eq]; linarith [(show 0 ≤ dist p q from dist_nonneg)]

noncomputable def cross : CrossHorseshoe.CrossForm S Q Bool where
  stable := M.stableOut
  unstable := M.inverse
  k := 1/2
  strict := by norm_num
  stableLip := M.stable_lip
  unstableLip := M.inverse_lip
  D := 4
  D_nonneg := by norm_num
  bounded := box_diam

theorem step_on_branch (s : Bool) (p : Box) :
    M.step (embed (p.1,M.inverse s p)) = embed (M.stableOut s p,p.2) := by
  apply Prod.ext
  · rfl
  · have h := M.root_eq s p
    unfold height at h
    change M.A*(1-(sign s*M.root s p)^2)+M.b*p.1.1.val+
      M.e₃ (branchArg s p (M.root s p)) = p.2.val
    rw [mul_pow,sign_sq,one_mul]
    exact h

/-- Every bi-infinite word is realized by a genuine orbit of the
ambient polynomial-plus-error return map. No cross-form hypothesis
is left for this explicit normal form. -/
theorem realized_orbit (s : ℤ → Bool) (i : ℤ) :
    M.step (embed (M.cross.code s i)) = embed (M.cross.code s (i+1)) := by
  obtain ⟨hx,hy⟩ := M.cross.code_equations s i
  change (M.cross.code s (i+1)).1 = M.stableOut (s i)
    ((M.cross.code s i).1,(M.cross.code s (i+1)).2) at hx
  change (M.cross.code s i).2 = M.inverse (s i)
    ((M.cross.code s i).1,(M.cross.code s (i+1)).2) at hy
  let p : Box := ((M.cross.code s i).1,(M.cross.code s (i+1)).2)
  have he : (M.cross.code s i) = (p.1,M.inverse (s i) p) := Prod.ext rfl hy
  calc
    M.step (embed (M.cross.code s i)) = M.step (embed (p.1,M.inverse (s i) p)) :=
      congrArg (M.step ∘ embed) he
    _ = embed (M.stableOut (s i) p,p.2) := M.step_on_branch _ _
    _ = embed (M.cross.code s (i+1)) := congrArg embed (Prod.ext hx.symm rfl)

/-- Sign of the unstable coordinate recovers the chosen branch. -/
theorem symbol_recovery (s : ℤ → Bool) (i : ℤ) :
    (0 < (embed (M.cross.code s i)).2) ↔ s i = true := by
  obtain ⟨_,hy⟩ := M.cross.code_equations s i
  let p : Box := ((M.cross.code s i).1,(M.cross.code s (i+1)).2)
  change (M.cross.code s i).2 = M.inverse (s i) p at hy
  change 0 < (M.cross.code s i).2.val ↔ s i = true
  rw [hy]
  change 0 < sign (s i)*M.root (s i) p ↔ s i = true
  have h := (M.root_mem (s i) p).1
  cases hs : s i <;> simp [sign,hs] at h ⊢ <;> linarith

/-- Distinct symbolic words give distinct full trajectories. Pointwise
injectivity of the coding at time zero would additionally use invertibility
of the ambient map; this theorem makes no such assumption. -/
theorem word_injective : Function.Injective (fun s : ℤ → Bool =>
    fun i : ℤ => embed (M.cross.code s i)) := by
  intro s t h
  funext i
  have hi := congrFun h i
  have he := congrArg Prod.snd hi
  have hs := M.symbol_recovery s i
  have ht := M.symbol_recovery t i
  rw [he] at hs
  have hh : s i = true ↔ t i = true := hs.symm.trans ht
  cases hsi : s i <;> cases hti : t i <;> simp [hsi,hti] at hh ⊢

/-- Algebraic rescaling of a quadratic transition, allowing signed scales.
For a+d_old*y^2 use d=-d_old. -/
theorem quadratic_scale (a d b r A x y : ℝ) (hr : r ≠ 0)
    (ha : a = A*r) (hd : d*r = A) :
    (a-d*(r*y)^2+b*(r*x))/r = A*(1-y^2)+b*x := by
  apply (div_eq_iff hr).2
  rw [ha, ← hd]
  ring

/-- A concrete unperturbed polynomial model, with nonzero coupling.
This example realizes all binary itineraries; it is not a Newhouse
parameter family. -/
noncomputable def exampleModel : Model where
  A := 8
  large := le_rfl
  b := 1/4
  bsmall := by norm_num
  e₁ := fun _ => 0
  e₂ := fun _ => 0
  e₃ := fun _ => 0
  l₁ := LipschitzWith.of_dist_le_mul (by intro p q; simp only [dist_self]; positivity)
  l₂ := LipschitzWith.of_dist_le_mul (by intro p q; simp only [dist_self]; positivity)
  l₃ := LipschitzWith.of_dist_le_mul (by intro p q; simp only [dist_self]; positivity)
  s₁ := by intro p; norm_num
  s₂ := by intro p; norm_num
  s₃ := by intro p; norm_num

end Model
export Model (step sign abs_sign sign_sq branchArg signedPoint branchArg_eq height height_cont
  endpoint_bracket root_exists root_lip root root_mem root_eq root_unique inverse stableOut
  inverse_lip actualArg_lip stable_lip cross step_on_branch realized_orbit symbol_recovery
  word_injective quadratic_scale exampleModel)
end ReturnHorseshoe
