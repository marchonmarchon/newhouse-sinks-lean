import TentThickness
import OneSidedLeaves

/-! Robust induced branches of the specific tent survivor set in GTS
(1993), p. 406. A finite family of return maps in angle coordinates is
assumed to satisfy explicit error bounds; the inverses and symbolic
leaves are constructed. The conversion from the smooth homoclinic map
to these induced return maps is not asserted here. -/
noncomputable section
namespace NearCriticalHorseshoe
open Set TentSurvivor

variable (N : ℕ)

def padding : ℝ := r N * a N / 16

theorem padding_pos (hN : 1 ≤ N) : 0 < padding N := by
  unfold padding
  exact div_pos (mul_pos (r_pos N) (a_bounds N hN).1) (by norm_num)

abbrev J := ↥(Icc (a N-padding N) (b N+padding N))
abbrev Symbol := Fin (N+1)

variable [Fact (1 ≤ N)]

noncomputable instance completeJ : CompleteSpace (J N) :=
  (isClosed_Icc : IsClosed (Icc (a N-padding N) (b N+padding N))).completeSpace_coe

instance nonemptyJ : Nonempty (J N) := ⟨⟨a N, by
  have hp := padding_pos N (Fact.out : 1 ≤ N)
  have ha := a_bounds N (Fact.out : 1 ≤ N)
  unfold b
  exact ⟨by linarith,by linarith [ha.2]⟩⟩⟩

/-- The entire padded target interval maps inside the padded source
strip, even with a perturbation of the target by at most δ/2. -/
theorem padded_branch (j : Symbol N) (y : J N) (e : ℝ)
    (he : |e| ≤ padding N/2) :
    lo N j.val-padding N ≤ branch j.val (y.val-e) ∧
    branch j.val (y.val-e) ≤ hi N j.val+padding N := by
  have hr := r_pos j.val
  have hr1 := r_le_one j.val
  have hp := padding_pos N (Fact.out : 1 ≤ N)
  have hy₁ := y.property.1
  have hy₂ := y.property.2
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have h₁ : c N-3*padding N/4 ≤ 1-(y.val-e)/2 := by
    unfold c; linarith
  have h₂ : 1-(y.val-e)/2 ≤ b N+3*padding N/4 := by
    unfold b; linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ hr.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₅ := mul_le_mul_of_nonneg_right hr1 hp.le
  unfold lo hi branch
  constructor <;> nlinarith only [h₃,h₄,h₅,hp]

theorem strip_in_J (j : Symbol N) {y : ℝ}
    (hy : lo N j.val-padding N ≤ y ∧ y ≤ hi N j.val+padding N) :
    y ∈ Icc (a N-padding N) (b N+padding N) := by
  have hN : 1 ≤ N := Fact.out
  have hj : j.val ≤ N := by have := j.isLt; omega
  have h₁ := (K_step N).mp (lo_mem N hN hj)
  have h₂ := (K_step N).mp (hi_mem N hN hj)
  exact ⟨by linarith [h₁.1.1,hy.1],by linarith [h₂.1.2,hy.2]⟩

/-- Every pair of distinct limiting first-level strips is separated by
at least 8δ; hence the padded strips are separated by at least 6δ. -/
theorem strip_gap (i j : Symbol N) (hij : i.val < j.val) :
    8*padding N ≤ lo N i.val-hi N j.val := by
  have hN : 1 ≤ N := Fact.out
  have hb : 0 ≤ b N := by linarith [(c_bounds N hN).1,(c_bounds N hN).2.1]
  have ha := (a_bounds N hN).1
  have hr := r_antitone (show i.val+1 ≤ j.val by omega)
  rw [r_succ] at hr
  have h₁ := mul_le_mul_of_nonneg_right hr hb
  have h₂ := mul_le_mul_of_nonneg_right
    (r_antitone (show i.val ≤ N by have := i.isLt; omega)) ha.le
  have h₃ : c N-b N/2 = a N/2 := by unfold c b; ring
  have h₄ := congrArg (fun x : ℝ => r i.val*x) h₃
  unfold padding lo hi
  nlinarith only [h₁,h₂,h₄]

theorem padded_separation (i j : Symbol N) (hij : i ≠ j) (x y : ℝ)
    (hx : lo N i.val-padding N ≤ x ∧ x ≤ hi N i.val+padding N)
    (hy : lo N j.val-padding N ≤ y ∧ y ≤ hi N j.val+padding N) :
    6*padding N ≤ |x-y| := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hg := strip_gap N i j h
    have hp := padding_pos N (Fact.out : 1 ≤ N)
    rw [abs_of_nonneg (by linarith [hx.1,hy.2] : 0 ≤ x-y)]
    linarith [hx.1,hy.2]
  · have hg := strip_gap N j i h
    have hp := padding_pos N (Fact.out : 1 ≤ N)
    rw [abs_of_nonpos (by linarith [hy.1,hx.2] : x-y ≤ 0)]
    linarith [hy.1,hx.2]

/-- Absolute Lipschitz estimate for the exact affine inverse, including
orientation reversal. -/
theorem affine_lip (j : ℕ) (x y : ℝ) :
    |branch j x-branch j y| ≤ (1/2)*|x-y| := by
  rw [show branch j x-branch j y = -(r j/2)*(x-y) by unfold branch; ring,
    abs_mul,abs_neg,abs_of_nonneg (by linarith [r_pos j] : 0 ≤ r j/2)]
  exact mul_le_mul_of_nonneg_right (by linarith [r_le_one j]) (abs_nonneg _)

section Parameters
variable {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]

/-- The j-th induced return has unstable output inv_j(y)+e_j(x,y).
Stable coordinates use an adapted product metric. All estimates are on
one common padded box; the source supplies neither these numerical
bounds nor the required finite-return chart automatically. -/
structure Model (A : Type*) [MetricSpace A] where
  stable : Symbol N → A × J N → A
  error : Symbol N → A × J N → ℝ
  stableLip : ∀ j, LipschitzWith (1/4 : NNReal) (stable j)
  errorLip : ∀ j, LipschitzWith (1/4 : NNReal) (error j)
  errorSmall : ∀ j p, |error j p| ≤ padding N/2
  D : ℝ
  Dnonneg : 0 ≤ D
  diam : ∀ p q : A × J N, dist p q ≤ D

namespace Model
variable {N} (M : Model N A)

noncomputable def update (j : Symbol N) (p : A × J N) (t : J N) : J N :=
  ⟨branch j.val (p.2.val-M.error j (p.1,t)),
    strip_in_J N j (padded_branch N j p.2 _ (M.errorSmall j (p.1,t)))⟩

omit [CompleteSpace A] [Nonempty A] in
theorem update_contract (j : Symbol N) (p : A × J N) :
    ContractingWith (1/8 : NNReal) (M.update j p) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro t u
  have h := (M.errorLip j).dist_le_mul (p.1,t) (p.1,u)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at h
  change dist (branch j.val (p.2.val-M.error j (p.1,t)))
    (branch j.val (p.2.val-M.error j (p.1,u))) ≤ _
  rw [Real.dist_eq]
  have h' := affine_lip j.val (p.2.val-M.error j (p.1,t)) (p.2.val-M.error j (p.1,u))
  rw [show p.2.val-M.error j (p.1,t)-(p.2.val-M.error j (p.1,u)) =
    -(M.error j (p.1,t)-M.error j (p.1,u)) by ring,abs_neg] at h'
  norm_num at h ⊢
  linarith

noncomputable def inverse (j : Symbol N) (p : A × J N) : J N :=
  ContractingWith.fixedPoint (M.update j p) (M.update_contract j p)

theorem inverse_eq (j : Symbol N) (p : A × J N) :
    (M.inverse j p).val = branch j.val (p.2.val-M.error j (p.1,M.inverse j p)) := by
  have h : M.update j p (M.inverse j p) = M.inverse j p :=
    (M.update_contract j p).fixedPoint_isFixedPt
  exact (congrArg Subtype.val h).symm

theorem inverse_strip (j : Symbol N) (p : A × J N) :
    lo N j.val-padding N ≤ (M.inverse j p).val ∧
    (M.inverse j p).val ≤ hi N j.val+padding N := by
  rw [M.inverse_eq]
  exact padded_branch N j p.2 _ (M.errorSmall j (p.1,M.inverse j p))

theorem inverse_forward (j : Symbol N) (p : A × J N) :
    inv j.val (M.inverse j p).val + M.error j (p.1,M.inverse j p) = p.2.val := by
  have h := congrArg (inv j.val) (M.inverse_eq j p)
  rw [inv_branch] at h
  linarith [h]

/-- The perturbation estimate is independent of N and j. Using the sum
bound for the product metric gives 5/7; this is enough for coding. -/
theorem inverse_lip (j : Symbol N) : LipschitzWith (3/4 : NNReal) (M.inverse j) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let t := M.inverse j p
  let u := M.inverse j q
  have h := affine_lip j.val (p.2.val-M.error j (p.1,t)) (q.2.val-M.error j (q.1,u))
  have he := (M.errorLip j).dist_le_mul (p.1,t) (q.1,u)
  rw [Real.dist_eq,Prod.dist_eq] at he
  have hp₁ : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hp₂ : |p.2.val-q.2.val| ≤ dist p q := by
    rw [← Real.dist_eq]
    change dist p.2 q.2 ≤ dist p q
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hx : max (dist p.1 q.1) (dist t u) ≤ dist p q+dist t u :=
    max_le (hp₁.trans (le_add_of_nonneg_right dist_nonneg)) (le_add_of_nonneg_left dist_nonneg)
  have herr := he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have htriangle : |p.2.val-M.error j (p.1,t)-(q.2.val-M.error j (q.1,u))| ≤
      |p.2.val-q.2.val| + |M.error j (p.1,t)-M.error j (q.1,u)| := by
    rw [show p.2.val-M.error j (p.1,t)-(q.2.val-M.error j (q.1,u)) =
      (p.2.val-q.2.val) + -(M.error j (p.1,t)-M.error j (q.1,u)) by ring]
    simpa only [abs_neg] using abs_add_le (p.2.val-q.2.val) (-(M.error j (p.1,t)-M.error j (q.1,u)))
  have ht : t.val = branch j.val (p.2.val-M.error j (p.1,t)) := M.inverse_eq j p
  have hu : u.val = branch j.val (q.2.val-M.error j (q.1,u)) := M.inverse_eq j q
  rw [← ht,← hu] at h
  change dist t u ≤ _
  rw [← Real.dist_eq] at h
  change dist t u ≤ (1/2)*_ at h
  norm_num at herr ⊢
  linarith [(show 0 ≤ dist p q from dist_nonneg)]

noncomputable def stableOut (j : Symbol N) (p : A × J N) : A :=
  M.stable j (p.1,M.inverse j p)

theorem stableOut_lip (j : Symbol N) : LipschitzWith (3/4 : NNReal) (M.stableOut j) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (M.inverse_lip j).dist_le_mul p q
  have hp : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs := (M.stableLip j).dist_le_mul (p.1,M.inverse j p) (q.1,M.inverse j q)
  rw [Prod.dist_eq] at hs
  have hu : dist (M.inverse j p) (M.inverse j q) ≤ dist p q := by
    norm_num at h
    linarith [(show 0 ≤ dist p q from dist_nonneg)]
  have hb := hs.trans (mul_le_mul_of_nonneg_left (max_le hp hu) (by positivity))
  change dist (M.stable j (p.1,M.inverse j p)) (M.stable j (q.1,M.inverse j q)) ≤ _
  norm_num at hb ⊢
  linarith [(show 0 ≤ dist p q from dist_nonneg)]

noncomputable def cross : CrossHorseshoe.CrossForm A (J N) (Symbol N) where
  stable := M.stableOut
  unstable := M.inverse
  k := 3/4
  strict := by norm_num
  stableLip := M.stableOut_lip
  unstableLip := M.inverse_lip
  D := M.D
  D_nonneg := M.Dnonneg
  bounded := M.diam

/-- Every bi-infinite induced symbolic orbit satisfies the original
branch equations, rather than merely the abstract cross-form update. -/
theorem realized (s : ℤ → Symbol N) (i : ℤ) :
    let p := M.cross.code s i
    let q := M.cross.code s (i+1)
    M.stable (s i) p = q.1 ∧ inv (s i).val p.2.val+M.error (s i) p = q.2.val := by
  dsimp
  obtain ⟨hx,hy⟩ := M.cross.code_equations s i
  change (M.cross.code s (i+1)).1 = M.stableOut (s i) ((M.cross.code s i).1,(M.cross.code s (i+1)).2) at hx
  change (M.cross.code s i).2 = M.inverse (s i) ((M.cross.code s i).1,(M.cross.code s (i+1)).2) at hy
  have he : M.cross.code s i = ((M.cross.code s i).1,
      M.inverse (s i) ((M.cross.code s i).1,(M.cross.code s (i+1)).2)) := Prod.ext rfl hy
  constructor
  · calc
      M.stable (s i) (M.cross.code s i) = M.stableOut (s i)
        ((M.cross.code s i).1,(M.cross.code s (i+1)).2) :=
          congrArg (M.stable (s i)) he
      _ = (M.cross.code s (i+1)).1 := hx.symm
  · calc
      inv (s i).val (M.cross.code s i).2.val+M.error (s i) (M.cross.code s i) =
        inv (s i).val (M.inverse (s i) ((M.cross.code s i).1,(M.cross.code s (i+1)).2)).val +
          M.error (s i) ((M.cross.code s i).1,M.inverse (s i) ((M.cross.code s i).1,(M.cross.code s (i+1)).2)) :=
            congrArg (fun p : A × J N => inv (s i).val p.2.val+M.error (s i) p) he
      _ = (M.cross.code s (i+1)).2.val := M.inverse_forward _ _

/-- Distinct first induced symbols give a definite separation of the
actual stable graphs, for every pair of stable base coordinates. -/
theorem leaf_separation (s t : ℕ → Symbol N) (x y : A) (h : s 0 ≠ t 0) :
    6*padding N ≤ |(M.cross.stableLeaf s x).val-(M.cross.stableLeaf t y).val| := by
  change 6*padding N ≤ |(M.cross.forwardCode s x 0).2.val-(M.cross.forwardCode t y 0).2.val|
  rw [(M.cross.forward_equations s x 0).2,(M.cross.forward_equations t y 0).2]
  exact padded_separation N _ _ h _ _ (M.inverse_strip _ _) (M.inverse_strip _ _)

/-- An elementary supremum argument: arbitrary finite prefixes cannot
magnify a small stable coupling into a large slope. -/
theorem small_leaf_lip (ε : NNReal) (herr : ∀ j, LipschitzWith ε (M.error j))
    (s : ℕ → Symbol N) : LipschitzWith ε (M.cross.stableLeaf s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let z := M.cross.forwardCode s x
  let w := M.cross.forwardCode s y
  let d (i : ℕ) := dist (z i).2 (w i).2
  have hz : dist z w ≤ dist x y := M.cross.forward_nonexpansive s x y
  have hbound (i : ℕ) : d i ≤ dist x y :=
    (le_max_right (dist (z i).1 (w i).1) (dist (z i).2 (w i).2)).trans
      (by rw [← Prod.dist_eq]; exact (BoundedContinuousFunction.dist_coe_le_dist i).trans hz)
  have heq (i : ℕ) : (z i).2.val = branch (s i).val
      ((z (i+1)).2.val-M.error (s i) (z i)) := by
    have h := (M.cross.forward_equations s x i).2
    change (z i).2 = M.inverse (s i) ((z i).1,(z (i+1)).2) at h
    calc
      (z i).2.val = (M.inverse (s i) ((z i).1,(z (i+1)).2)).val := congrArg Subtype.val h
      _ = _ := by rw [M.inverse_eq,← h]
  have feq (i : ℕ) : (w i).2.val = branch (s i).val
      ((w (i+1)).2.val-M.error (s i) (w i)) := by
    have h := (M.cross.forward_equations s y i).2
    change (w i).2 = M.inverse (s i) ((w i).1,(w (i+1)).2) at h
    calc
      (w i).2.val = (M.inverse (s i) ((w i).1,(w (i+1)).2)).val := congrArg Subtype.val h
      _ = _ := by rw [M.inverse_eq,← h]
  have hstep (i : ℕ) : d i ≤ (1/2)*(d (i+1)+(ε : ℝ)*dist x y) := by
    have h := affine_lip (s i).val ((z (i+1)).2.val-M.error (s i) (z i))
      ((w (i+1)).2.val-M.error (s i) (w i))
    rw [← heq i,← feq i] at h
    have herr' := (herr (s i)).dist_le_mul (z i) (w i)
    rw [Real.dist_eq] at herr'
    have he := herr'.trans (mul_le_mul_of_nonneg_left
      (show dist (z i) (w i) ≤ dist x y from (BoundedContinuousFunction.dist_coe_le_dist i).trans hz) ε.coe_nonneg)
    rw [show (z (i+1)).2.val-M.error (s i) (z i)-((w (i+1)).2.val-M.error (s i) (w i)) =
      ((z (i+1)).2.val-(w (i+1)).2.val)+ -(M.error (s i) (z i)-M.error (s i) (w i)) by ring] at h
    have ht := abs_add_le ((z (i+1)).2.val-(w (i+1)).2.val)
      (-(M.error (s i) (z i)-M.error (s i) (w i)))
    rw [abs_neg] at ht
    rw [← Real.dist_eq] at h
    change d i ≤ _ at h
    have hh : |(z (i+1)).2.val-(w (i+1)).2.val| = d (i+1) :=
      (Real.dist_eq (z (i+1)).2.val (w (i+1)).2.val).symm
    rw [hh] at ht
    linarith
  let U := sSup (Set.range d)
  have hb : BddAbove (Set.range d) := ⟨dist x y, by rintro _ ⟨i,rfl⟩; exact hbound i⟩
  have hu (i : ℕ) : d i ≤ U := le_csSup hb ⟨i,rfl⟩
  have hU : U ≤ (1/2)*(U+(ε : ℝ)*dist x y) := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨i,rfl⟩
    exact (hstep i).trans (by linarith [hu (i+1)])
  change d 0 ≤ _
  linarith [hu 0]

end Model
export Model (update update_contract inverse inverse_eq inverse_strip inverse_forward
  inverse_lip stableOut stableOut_lip cross realized leaf_separation small_leaf_lip)
end Parameters
end NearCriticalHorseshoe
