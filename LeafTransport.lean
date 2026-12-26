import FirstHorseshoeSlope
import NearCriticalSlope

/-!
# Transport of the distance between two stable graphs

For both return models, take the sequence of bases from the first leaf's
actual forward orbit. The next gap is controlled by the vertical secant
of the map plus the cost of moving the second future leaf to that same
base. This proves the gap recurrence used in the derivative comparison.
-/

noncomputable section
open Set RelativeSlope

namespace CrossHorseshoe

def dropWord {S : Type*} (s : ℕ → S) (i : ℕ) : ℕ → S := fun k => s (i+k)

@[simp] theorem dropWord_zero {S : Type*} (s : ℕ → S) : dropWord s 0 = s := by
  funext k
  simp [dropWord]

theorem dropWord_add {S : Type*} (s : ℕ → S) (i j : ℕ) :
    dropWord (dropWord s i) j = dropWord s (i+j) := by
  funext k
  simp [dropWord, Nat.add_assoc]

namespace CrossForm
variable {A B S : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]
  (C : CrossForm A B S)

def base (s : ℕ → S) (a : A) (i : ℕ) : A := (C.forwardCode s a i).1

@[simp] theorem base_zero (s : ℕ → S) (a : A) : C.base s a 0 = a :=
  C.forward_initial s a

/-- A tail of the sequence solves the shifted problem with its actual initial base. -/
theorem forward_tail (s : ℕ → S) (a : A) (i k : ℕ) :
    C.forwardCode (dropWord s i) (C.base s a i) k = C.forwardCode s a (i+k) := by
  let z : HalfSeq (A × B) := BoundedContinuousFunction.mkOfDiscrete
    (fun j : ℕ => C.forwardCode s a (i+j)) C.D (fun _ _ => C.bounded _ _)
  have hz : C.forwardUpdate (dropWord s i) (C.base s a i) z = z := by
    apply BoundedContinuousFunction.ext
    intro j
    cases j with
    | zero =>
      rw [forwardUpdate_zero]
      exact Prod.ext rfl (C.forward_equations s a i).2.symm
    | succ j =>
      rw [forwardUpdate_succ]
      exact Prod.ext (C.forward_equations s a (i+j)).1.symm
        (C.forward_equations s a (i+(j+1))).2.symm
  have h := (C.forward_contracting (dropWord s i) (C.base s a i)).fixedPoint_unique'
    (C.forward_fixed _ _) hz
  exact congrArg (fun w : HalfSeq (A × B) => w k) h

theorem base_tail (s : ℕ → S) (a : A) (i k : ℕ) :
    C.base (dropWord s i) (C.base s a i) k = C.base s a (i+k) :=
  congrArg Prod.fst (C.forward_tail s a i k)

theorem leaf_tail (s : ℕ → S) (a : A) (i : ℕ) :
    C.stableLeaf (dropWord s i) (C.base s a i) = (C.forwardCode s a i).2 :=
  congrArg Prod.snd (C.forward_tail s a i 0)

/-- The distance between the next two leaves evaluated over a common base. -/
theorem move_base (s t : ℕ → S) (a : A) (V W : ℝ) (L : NNReal)
    (hL : LipschitzWith L (C.stableLeaf (dropWord t 1)))
    (hx : dist (C.base s a 1) (C.base t a 1) ≤ V * dist (C.stableLeaf s a) (C.stableLeaf t a))
    (hy : dist (C.forwardCode s a 1).2 (C.forwardCode t a 1).2 ≤
      W * dist (C.stableLeaf s a) (C.stableLeaf t a)) :
    dist (C.stableLeaf (dropWord s 1) (C.base s a 1))
      (C.stableLeaf (dropWord t 1) (C.base s a 1)) ≤
        (W + (L:ℝ)*V) * dist (C.stableLeaf s a) (C.stableLeaf t a) := by
  have h := hL.dist_le_mul (C.base t a 1) (C.base s a 1)
  rw [C.leaf_tail,dist_comm (C.base t a 1)] at h
  rw [C.leaf_tail,add_mul,mul_assoc]
  exact (dist_triangle _ (C.forwardCode t a 1).2 _).trans
    (add_le_add hy (h.trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)))

theorem iterate_gap (s t : ℕ → S) (a : A) (G : S → ℝ)
    (hstep : ∀ u v : ℕ → S, ∀ b : A, u 0 = v 0 →
      dist (C.stableLeaf (dropWord u 1) (C.base u b 1))
        (C.stableLeaf (dropWord v 1) (C.base u b 1)) ≤
          G (u 0) * dist (C.stableLeaf u b) (C.stableLeaf v b))
    (i : ℕ) (h : s i = t i) :
    dist (C.stableLeaf (dropWord s (i+1)) (C.base s a (i+1)))
      (C.stableLeaf (dropWord t (i+1)) (C.base s a (i+1))) ≤
        G (s i) * dist (C.stableLeaf (dropWord s i) (C.base s a i))
          (C.stableLeaf (dropWord t i) (C.base s a i)) := by
  have h' := hstep (dropWord s i) (dropWord t i) (C.base s a i) h
  rw [dropWord_add,dropWord_add,C.base_tail] at h'
  exact h'

end CrossForm
end CrossHorseshoe

open CrossHorseshoe

namespace ReturnHorseshoe.Model
open FirstHorseshoeSlope

variable (M : Model)

theorem forward_tight (s : ℕ → Bool) (a : S) :
    |(M.cross.stableLeaf s a).val| ≤ 6/5 := by
  let p : Box := ((M.cross.forwardCode s a 0).1,(M.cross.forwardCode s a 1).2)
  have he : M.cross.stableLeaf s a = M.inverse (s 0) p :=
    (M.cross.forward_equations s a 0).2
  rw [he]
  change |sign (s 0)*M.root (s 0) p| ≤ _
  have ht := M.root_tight (s 0) p
  rw [abs_mul,abs_sign,one_mul,abs_of_nonneg (by linarith [ht.1] : 0 ≤ M.root (s 0) p)]
  exact ht.2

theorem graph_step (s : ℕ → Bool) (a : S) :
    M.step ((a.1.val,a.2.val),(M.cross.stableLeaf s a).val) =
      embed (M.cross.forwardCode s a 1) := by
  have h := M.forward_realized_orbit s a 0
  have he : embed (M.cross.forwardCode s a 0) =
      ((a.1.val,a.2.val),(M.cross.stableLeaf s a).val) := by
    unfold embed
    rw [M.cross.forward_initial]
    rfl
  rw [he] at h
  exact h

theorem aligned_gap_step (s t : ℕ → Bool) (a : S) :
    dist (M.cross.stableLeaf (dropWord s 1) (M.cross.base s a 1))
      (M.cross.stableLeaf (dropWord t 1) (M.cross.base s a 1)) ≤
        gapGrowth M.A * dist (M.cross.stableLeaf s a) (M.cross.stableLeaf t a) := by
  have hv := M.normal_form_secants (a.1.val,a.2.val) _ _
    (M.forward_tight s a) (M.forward_tight t a)
  rw [M.graph_step,M.graph_step] at hv
  have he : gapGrowth M.A = ((12/5)*M.A+1/4) + ((1/4:NNReal):ℝ)*(5/4) := by
    norm_num [gapGrowth]
    <;> ring
  rw [he]
  apply M.cross.move_base s t a _ _ _ (M.stableLeaf_lip_quarter _)
  · simpa only [Real.dist_eq] using hv.1
  · simpa only [Real.dist_eq] using hv.2

/-- For the first horseshoe, the gap estimate is a consequence of the
model. The bound on the two derivative fields and their one-step
recurrence are still required. -/
theorem relative_along_orbit (C : ℝ) (hC : 0 ≤ C)
    (s t : ℕ → Bool) (hst : s ≠ t) (a : S)
    (slope : (ℕ → Bool) → S → Covector (ℝ × ℝ))
    (hsl : ∀ w x, ‖slope w x‖ ≤ 1/4)
    (hstep : ∀ i, s i = t i →
      expansion M.A * ‖slope (dropWord s i) (M.cross.base s a i) -
        slope (dropWord t i) (M.cross.base s a i)‖ ≤
      speed * ‖slope (dropWord s (i+1)) (M.cross.base s a (i+1)) -
        slope (dropWord t (i+1)) (M.cross.base s a (i+1))‖ +
      C * |(M.cross.stableLeaf (dropWord s i) (M.cross.base s a i)).val -
        (M.cross.stableLeaf (dropWord t i) (M.cross.base s a i)).val|) :
    ‖slope s a - slope t a‖ ≤
      (1/3+4*C) * |(M.cross.stableLeaf s a).val - (M.cross.stableLeaf t a).val| := by
  have hg := M.cross.iterate_gap s t a (fun _ => gapGrowth M.A)
    (fun u v b _ => M.aligned_gap_step u v b)
  have hr := actual_leaf_relative M C hC s t hst (M.cross.base s a) slope hsl
    (fun i hi => hg i hi) hstep
  simpa only [CrossForm.base_zero] using hr

end ReturnHorseshoe.Model

namespace NearCriticalHorseshoe.Model
open TentSurvivor

variable {N : ℕ} [Fact (1 ≤ N)] {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
variable (M : Model N A)

theorem graph_step (s : ℕ → Symbol N) (a : A) :
    M.stable (s 0) (a,M.cross.stableLeaf s a) = M.cross.base s a 1 ∧
    inv (s 0).val (M.cross.stableLeaf s a).val + M.error (s 0) (a,M.cross.stableLeaf s a) =
      (M.cross.forwardCode s a 1).2.val := by
  let p : A × J N := (a,(M.cross.forwardCode s a 1).2)
  have hh := M.cross.forward_equations s a 0
  rw [M.cross.forward_initial] at hh
  have he : M.cross.stableLeaf s a = M.inverse (s 0) p := hh.2
  rw [he]
  exact ⟨hh.1.symm,M.inverse_forward _ _⟩

theorem aligned_gap_step (s t : ℕ → Symbol N) (a : A) (hst : s 0 = t 0) :
    dist (M.cross.stableLeaf (dropWord s 1) (M.cross.base s a 1))
      (M.cross.stableLeaf (dropWord t 1) (M.cross.base s a 1)) ≤
        growth (rate (s 0).val) *
          dist (M.cross.stableLeaf s a) (M.cross.stableLeaf t a) := by
  have hv := induced_secants N M (s 0) a (M.cross.stableLeaf s a) (M.cross.stableLeaf t a)
  have ht := M.graph_step t a
  rw [← hst] at ht
  rw [(M.graph_step s a).1,ht.1,(M.graph_step s a).2,ht.2] at hv
  have he : growth (rate (s 0).val) =
      (rate (s 0).val+1/4) + ((3/4:NNReal):ℝ)*(1/4) := by
    norm_num [growth]
    <;> ring
  rw [he]
  apply M.cross.move_base s t a _ _ _ (show LipschitzWith (3/4 : NNReal)
      (M.cross.stableLeaf (dropWord t 1)) from M.cross.stableLeaf_lip _)
  · exact hv.1
  · exact hv.2

theorem relative_along_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s t : ℕ → Symbol N) (hst : s ≠ t) (a : A)
    (slope : (ℕ → Symbol N) → A → Covector E) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hsl : ∀ w x, ‖slope w x‖ ≤ K)
    (hstep : ∀ i, s i = t i →
      expansion (rate (s i).val) * ‖slope (dropWord s i) (M.cross.base s a i) -
        slope (dropWord t i) (M.cross.base s a i)‖ ≤
      speed * ‖slope (dropWord s (i+1)) (M.cross.base s a (i+1)) -
        slope (dropWord t (i+1)) (M.cross.base s a (i+1))‖ +
      C * |(M.cross.stableLeaf (dropWord s i) (M.cross.base s a i)).val -
        (M.cross.stableLeaf (dropWord t i) (M.cross.base s a i)).val|) :
    ‖slope s a - slope t a‖ ≤ (3*C+K/(3*padding N)) *
      |(M.cross.stableLeaf s a).val - (M.cross.stableLeaf t a).val| := by
  have hg := M.cross.iterate_gap s t a (fun j => growth (rate j.val)) M.aligned_gap_step
  have hr := actual_induced_relative N M s t hst (M.cross.base s a) slope C K hC hK hsl
    (fun i hi => hg i hi) hstep
  simpa only [CrossForm.base_zero] using hr

end NearCriticalHorseshoe.Model

