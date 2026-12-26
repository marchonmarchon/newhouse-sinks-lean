import CrossHorseshoe
import ReturnHorseshoe

/-! Stable and unstable graph leaves for a cross-form strip system.
The leaves are constructed, rather than postulated. These results are
metric (Lipschitz), not a smooth invariant-foliation theorem. -/
namespace CrossHorseshoe
open Function

variable {A B S : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]
variable (C : CrossForm A B S)

abbrev HalfSeq (X : Type*) [MetricSpace X] := BoundedContinuousFunction ℕ X

local instance halfSeq_nonempty (X : Type*) [MetricSpace X] [Nonempty X] : Nonempty (HalfSeq X) :=
  ⟨BoundedContinuousFunction.const ℕ (Classical.choice ‹Nonempty X›)⟩

namespace CrossForm

/-- Prescribe the stable coordinate at time zero; solve all remaining
cross equations simultaneously. -/
noncomputable def forwardUpdate (s : ℕ → S) (a : A)
    (z : HalfSeq (A × B)) : HalfSeq (A × B) :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun i => ((match i with
                | 0 => a
                | n+1 => C.stable (s n) ((z n).1,(z (n+1)).2)),
               C.unstable (s i) ((z i).1,(z (i+1)).2))) C.D
    (fun _ _ => C.bounded _ _)

omit [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B] in
@[simp] theorem forwardUpdate_zero (s : ℕ → S) (a : A) (z : HalfSeq (A × B)) :
    C.forwardUpdate s a z 0 = (a,C.unstable (s 0) ((z 0).1,(z 1).2)) := by
  rfl

omit [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B] in
@[simp] theorem forwardUpdate_succ (s : ℕ → S) (a : A) (z : HalfSeq (A × B)) (n : ℕ) :
    C.forwardUpdate s a z (n+1) =
      (C.stable (s n) ((z n).1,(z (n+1)).2),
       C.unstable (s (n+1)) ((z (n+1)).1,(z (n+2)).2)) := by
  rfl

private theorem half_cross_dist (z w : HalfSeq (A × B)) (i j : ℕ) :
    dist ((z i).1,(z j).2) ((w i).1,(w j).2) ≤ dist z w := by
  exact mixed_dist
    (BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) i)
    (BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) j)

/-- The boundary condition does not increase the contraction constant. -/
theorem forward_contracting (s : ℕ → S) (a : A) :
    ContractingWith C.k (C.forwardUpdate s a) := by
  refine ⟨C.strict, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro i
  cases i with
  | zero =>
    simp only [forwardUpdate_zero, Prod.dist_eq, dist_self]
    apply max_le
    · positivity
    · exact ((C.unstableLip (s 0)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (half_cross_dist z w 0 1) C.k.coe_nonneg)
  | succ n =>
    simp only [forwardUpdate_succ, Prod.dist_eq]
    exact max_le
      (((C.stableLip (s n)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (half_cross_dist z w n (n+1)) C.k.coe_nonneg))
      (((C.unstableLip (s (n+1))).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (half_cross_dist z w (n+1) (n+2)) C.k.coe_nonneg))

noncomputable def forwardCode (s : ℕ → S) (a : A) : HalfSeq (A × B) :=
  ContractingWith.fixedPoint (C.forwardUpdate s a) (C.forward_contracting s a)

theorem forward_fixed (s : ℕ → S) (a : A) :
    C.forwardUpdate s a (C.forwardCode s a) = C.forwardCode s a :=
  (C.forward_contracting s a).fixedPoint_isFixedPt

theorem forward_initial (s : ℕ → S) (a : A) : (C.forwardCode s a 0).1 = a := by
  have h := congrArg (fun z : HalfSeq (A × B) => (z 0).1) (C.forward_fixed s a)
  simpa only [forwardUpdate_zero] using h.symm

theorem forward_equations (s : ℕ → S) (a : A) (n : ℕ) :
    (C.forwardCode s a (n+1)).1 =
      C.stable (s n) ((C.forwardCode s a n).1,(C.forwardCode s a (n+1)).2) ∧
    (C.forwardCode s a n).2 =
      C.unstable (s n) ((C.forwardCode s a n).1,(C.forwardCode s a (n+1)).2) := by
  have h₁ := congrArg (fun z : HalfSeq (A × B) => (z (n+1)).1) (C.forward_fixed s a)
  have h₂ := congrArg (fun z : HalfSeq (A × B) => (z n).2) (C.forward_fixed s a)
  refine ⟨?_,?_⟩
  · simpa only [forwardUpdate_succ] using h₁.symm
  · cases n with
    | zero => simpa only [forwardUpdate_zero] using h₂.symm
    | succ n => simpa only [forwardUpdate_succ] using h₂.symm

/-- No factor 1/(1-k) is needed: the boundary enters only one coordinate,
so the appropriate sup-norm comparison uses max rather than sum. -/
theorem forward_nonexpansive (s : ℕ → S) (a b : A) :
    dist (C.forwardCode s a) (C.forwardCode s b) ≤ dist a b := by
  let z := C.forwardCode s a
  let w := C.forwardCode s b
  have h : dist z w ≤ max (dist a b) ((C.k : ℝ)*dist z w) := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro i
    have hz : C.forwardUpdate s a z i = z i :=
      congrArg (fun u : HalfSeq (A × B) => u i) (C.forward_fixed s a)
    have hw : C.forwardUpdate s b w i = w i :=
      congrArg (fun u : HalfSeq (A × B) => u i) (C.forward_fixed s b)
    rw [← hz, ← hw]
    cases i with
    | zero =>
      simp only [forwardUpdate_zero, Prod.dist_eq]
      exact max_le (le_max_left _ _)
        ((((C.unstableLip (s 0)).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (half_cross_dist z w 0 1) C.k.coe_nonneg)).trans
          (le_max_right _ _))
    | succ n =>
      simp only [forwardUpdate_succ, Prod.dist_eq]
      exact max_le
        ((((C.stableLip (s n)).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (half_cross_dist z w n (n+1)) C.k.coe_nonneg)).trans
          (le_max_right _ _))
        ((((C.unstableLip (s (n+1))).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (half_cross_dist z w (n+1) (n+2)) C.k.coe_nonneg)).trans
          (le_max_right _ _))
  by_contra! hn
  change dist a b < dist z w at hn
  have hd : 0 < dist z w := lt_of_le_of_lt dist_nonneg hn
  have hk : (C.k : ℝ) < 1 := by exact_mod_cast C.strict
  have hm : (C.k : ℝ)*dist z w < dist z w := by nlinarith
  exact (not_lt_of_ge h) (max_lt_iff.mpr ⟨hn,hm⟩)

/-- A full stable leaf is a graph over the stable coordinate. -/
noncomputable def stableLeaf (s : ℕ → S) (a : A) : B := (C.forwardCode s a 0).2

theorem stableLeaf_lip (s : ℕ → S) : LipschitzWith C.k (C.stableLeaf s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (C.forwardCode s a 0).2 (C.forwardCode s b 0).2 ≤ _
  rw [(C.forward_equations s a 0).2,(C.forward_equations s b 0).2]
  exact ((C.unstableLip (s 0)).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left
      ((half_cross_dist (C.forwardCode s a) (C.forwardCode s b) 0 1).trans
        (C.forward_nonexpansive s a b)) C.k.coe_nonneg)

/-- Uniform exponential decay for all points on the same future leaf. -/
theorem forward_decay (s : ℕ → S) (a b : A) (n i : ℕ) (hi : n ≤ i) :
    dist (C.forwardCode s a i) (C.forwardCode s b i) ≤ (C.k : ℝ)^n * dist a b := by
  induction n generalizing i with
  | zero =>
    simpa only [pow_zero,one_mul] using
      (BoundedContinuousFunction.dist_coe_le_dist i).trans (C.forward_nonexpansive s a b)
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      have hi' : n ≤ i := by omega
      let z := C.forwardCode s a
      let w := C.forwardCode s b
      have h₀ := ih i hi'
      have h₁ := ih (i+1) (by omega)
      have h₂ := ih (i+2) (by omega)
      have hleft : dist ((z i).1,(z (i+1)).2) ((w i).1,(w (i+1)).2) ≤
          (C.k : ℝ)^n * dist a b := by
        exact mixed_dist h₀ h₁
      have hright : dist ((z (i+1)).1,(z (i+2)).2) ((w (i+1)).1,(w (i+2)).2) ≤
          (C.k : ℝ)^n * dist a b := by
        exact mixed_dist h₁ h₂
      rw [Prod.dist_eq,pow_succ, mul_comm ((C.k : ℝ)^n), mul_assoc]
      apply max_le
      · rw [(C.forward_equations s a i).1,(C.forward_equations s b i).1]
        exact ((C.stableLip (s i)).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left hleft C.k.coe_nonneg)
      · rw [(C.forward_equations s a (i+1)).2,(C.forward_equations s b (i+1)).2]
        exact ((C.unstableLip (s (i+1))).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left hright C.k.coe_nonneg)

/-- The entire forward graph consists of genuine trajectories, if the
cross form is a representation of the indicated map. -/
theorem forward_orbit (F : A × B → A × B)
    (hgraph : ∀ (s : S) (x : A) (y' : B),
      F (x,C.unstable s (x,y')) = (C.stable s (x,y'),y'))
    (s : ℕ → S) (a : A) (i : ℕ) :
    F (C.forwardCode s a i) = C.forwardCode s a (i+1) := by
  obtain ⟨hx,hy⟩ := C.forward_equations s a i
  let p := C.forwardCode s a i
  let q := C.forwardCode s a (i+1)
  have he : p = (p.1,C.unstable (s i) (p.1,q.2)) := Prod.ext rfl hy
  calc
    F p = F (p.1,C.unstable (s i) (p.1,q.2)) := congrArg F he
    _ = (C.stable (s i) (p.1,q.2),q.2) := hgraph _ _ _
    _ = q := Prod.ext hx.symm rfl

/-- Distinct future labels give disjoint graph leaves, provided that
inverse strip labels can be recovered from an input point. -/
theorem stableLeaf_label_unique (F : A × B → A × B)
    (hgraph : ∀ (s : S) (x : A) (y' : B),
      F (x,C.unstable s (x,y')) = (C.stable s (x,y'),y'))
    (hsep : ∀ (s t : S) (x : A) (y v : B),
      C.unstable s (x,y) = C.unstable t (x,v) → s = t)
    (s t : ℕ → S) (a : A) (h : C.stableLeaf s a = C.stableLeaf t a) : s = t := by
  have hz : ∀ i, C.forwardCode s a i = C.forwardCode t a i := by
    intro i
    induction i with
    | zero => exact Prod.ext ((C.forward_initial s a).trans (C.forward_initial t a).symm) h
    | succ i ih => rw [← C.forward_orbit F hgraph s a i,← C.forward_orbit F hgraph t a i,ih]
  funext i
  have hs := (C.forward_equations s a i).2
  have ht := (C.forward_equations t a i).2
  rw [hz i,hz (i+1)] at hs
  exact hsep _ _ _ _ _ (hs.symm.trans ht)

/-- Swap stable and unstable coordinates, and reverse time. -/
def dual : CrossForm B A S where
  stable := fun s p => C.unstable s (p.2,p.1)
  unstable := fun s p => C.stable s (p.2,p.1)
  k := C.k
  strict := C.strict
  stableLip := by
    intro s; apply LipschitzWith.of_dist_le_mul; intro p q
    have h := (C.unstableLip s).dist_le_mul (p.2,p.1) (q.2,q.1)
    simpa only [Prod.dist_eq,max_comm] using h
  unstableLip := by
    intro s; apply LipschitzWith.of_dist_le_mul; intro p q
    have h := (C.stableLip s).dist_le_mul (p.2,p.1) (q.2,q.1)
    simpa only [Prod.dist_eq,max_comm] using h
  D := C.D
  D_nonneg := C.D_nonneg
  bounded := by
    intro p q
    have h := C.bounded (p.2,p.1) (q.2,q.1)
    simpa only [Prod.dist_eq,max_comm] using h

noncomputable def unstableLeaf (s : ℕ → S) (b : B) : A := C.dual.stableLeaf s b

theorem unstableLeaf_lip (s : ℕ → S) : LipschitzWith C.k (C.unstableLeaf s) :=
  C.dual.stableLeaf_lip s

/-- For any inverse map G satisfying the cross equations, the dual
cross equations really describe backwards dynamics. -/
theorem dual_representation (F G : A × B → A × B)
    (hGF : ∀ p, G (F p) = p)
    (hgraph : ∀ (s : S) (x : A) (y' : B),
      F (x,C.unstable s (x,y')) = (C.stable s (x,y'),y'))
    (s : S) (y' : B) (x : A) :
    (G (C.dual.unstable s (y',x),y')).swap = (C.dual.stable s (y',x),x) := by
  have h := congrArg G (hgraph s x y')
  rw [hGF] at h
  change (G (C.stable s (x,y'),y')).swap = (C.unstable s (x,y'),x)
  rw [← h]
  rfl

/-- Local product structure: every past leaf meets every future leaf
at exactly one point. This proves a geometric intersection, not merely
an intersection of their symbolic labels. -/
theorem leaf_intersection (s t : ℕ → S) :
    ∃! p : A × B, p.2 = C.stableLeaf s p.1 ∧ p.1 = C.unstableLeaf t p.2 := by
  let T : A × B → A × B := fun p => (C.unstableLeaf t p.2,C.stableLeaf s p.1)
  have hT : ContractingWith C.k T := by
    refine ⟨C.strict,LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change max (dist (C.unstableLeaf t p.2) (C.unstableLeaf t q.2))
      (dist (C.stableLeaf s p.1) (C.stableLeaf s q.1)) ≤ _
    exact max_le
      (((C.unstableLeaf_lip t).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _) C.k.coe_nonneg))
      (((C.stableLeaf_lip s).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) C.k.coe_nonneg))
  let p := ContractingWith.fixedPoint T hT
  have hp : T p = p := hT.fixedPoint_isFixedPt
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · exact (congrArg Prod.snd hp).symm
  · exact (congrArg Prod.fst hp).symm
  · intro q hq
    exact hT.fixedPoint_unique (show T q = q from Prod.ext hq.2.symm hq.1.symm)

end CrossForm
export CrossForm (forwardUpdate forwardUpdate_zero forwardUpdate_succ forward_contracting
  forwardCode forward_fixed forward_initial forward_equations forward_nonexpansive stableLeaf
  stableLeaf_lip forward_decay forward_orbit stableLeaf_label_unique dual unstableLeaf
  unstableLeaf_lip dual_representation leaf_intersection)
end CrossHorseshoe


namespace ReturnHorseshoe
open Set

namespace Model
variable (M : Model)

/-- Specialization to the actual ambient return-map model from the
previous stage. The map need not carry the entire box into itself. -/
theorem forward_realized_orbit (s : ℕ → Bool) (a : S) (i : ℕ) :
    M.step (embed (M.cross.forwardCode s a i)) =
      embed (M.cross.forwardCode s a (i+1)) := by
  obtain ⟨hx,hy⟩ := M.cross.forward_equations s a i
  change (M.cross.forwardCode s a (i+1)).1 = M.stableOut (s i)
    ((M.cross.forwardCode s a i).1,(M.cross.forwardCode s a (i+1)).2) at hx
  change (M.cross.forwardCode s a i).2 = M.inverse (s i)
    ((M.cross.forwardCode s a i).1,(M.cross.forwardCode s a (i+1)).2) at hy
  let p : Box := ((M.cross.forwardCode s a i).1,(M.cross.forwardCode s a (i+1)).2)
  have he : M.cross.forwardCode s a i = (p.1,M.inverse (s i) p) := Prod.ext rfl hy
  calc
    _ = M.step (embed (p.1,M.inverse (s i) p)) := congrArg (M.step ∘ embed) he
    _ = embed (M.stableOut (s i) p,p.2) := M.step_on_branch _ _
    _ = _ := congrArg embed (Prod.ext hx.symm rfl)

theorem forward_realized_decay (s : ℕ → Bool) (a b : S) (i : ℕ) :
    dist (embed (M.cross.forwardCode s a i)) (embed (M.cross.forwardCode s b i)) ≤
      (1/2:ℝ)^i * dist a b := by
  rw [embed_dist]
  have h := M.cross.forward_decay s a b i i le_rfl
  change dist (M.cross.forwardCode s a i) (M.cross.forwardCode s b i) ≤
    (1/2:ℝ)^i * dist a b at h
  exact h

/-- The sign recovers the next strip from every point on a future leaf. -/
theorem forward_symbol (s : ℕ → Bool) (a : S) (i : ℕ) :
    (0 < (embed (M.cross.forwardCode s a i)).2) ↔ s i = true := by
  obtain ⟨_,hy⟩ := M.cross.forward_equations s a i
  let p : Box := ((M.cross.forwardCode s a i).1,(M.cross.forwardCode s a (i+1)).2)
  change (M.cross.forwardCode s a i).2 = M.inverse (s i) p at hy
  change 0 < (M.cross.forwardCode s a i).2.val ↔ s i = true
  rw [hy]
  change 0 < sign (s i)*M.root (s i) p ↔ s i = true
  have h := (M.root_mem (s i) p).1
  cases hs : s i <;> simp [sign,hs] at h ⊢ <;> linarith

end Model
export Model (forward_realized_orbit forward_realized_decay forward_symbol)
end ReturnHorseshoe
