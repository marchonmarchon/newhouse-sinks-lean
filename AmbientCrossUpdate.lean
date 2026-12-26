import SecondOrderLeaves

/-! Ambient Banach-space version of the one-sided cross-form graph transform.
The finite-dimensional stable and inverse-unstable branches are prescribed
on a common ambient domain. A separate extension/identification lemma is
needed when they originally exist only on compact boxes. -/
namespace AmbientCrossUpdate
open UniformSequenceJets
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

abbrev State (A B : Type*) := A × B

/-- A fixed future itinerary is absorbed in the indexed branch functions.
The time-zero stable coordinate is prescribed by boundary. -/
def crossStencil (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (i : ℕ) (q : Stencil (State A B)) : State A B :=
  (match i with
    | 0 => boundary q.1
    | n+1 => stable q.1 n (q.2.1.1,q.2.2.1.2),
   unstable q.1 i (q.2.2.1.1,q.2.2.2.2))

/-- An ambient update with actual cross-form coordinate equations.
The boundedness premise is on the branch values along each bounded
sequence, not a uniform bound on the whole ambient space. -/
noncomputable def update (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (hbounded : ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M)
    (q : Domain (State A B)) : Seq (State A B) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => crossStencil stable unstable boundary i (stencil i q))
    (Classical.choose (hbounded q)) (Classical.choose_spec (hbounded q))

@[simp] theorem update_apply (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (hbounded : ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M)
    (q : Domain (State A B)) (i : ℕ) :
    update stable unstable boundary hbounded q i =
      crossStencil stable unstable boundary i (stencil i q) := rfl

private theorem cross_norm_bound (z : Seq (State A B)) (i j : ℕ) :
    ‖((z i).1,(z j).2)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact max_le ((le_max_left _ _).trans (BoundedContinuousFunction.norm_coe_le_norm z i))
    ((le_max_right _ _).trans (BoundedContinuousFunction.norm_coe_le_norm z j))

/-- Uniform branch Lipschitz bounds and uniform values at the origin
suffice for well-definedness on bounded sequences. -/
theorem bounded_of_origin (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (k : NNReal) (hs : ∀ t i, LipschitzWith k (stable t i))
    (hu : ∀ t i, LipschitzWith k (unstable t i))
    (h0 : ∀ t, ∃ M : ℝ, ∀ i, ‖stable t i 0‖ ≤ M ∧ ‖unstable t i 0‖ ≤ M) :
    ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M := by
  intro q
  obtain ⟨M,hM⟩ := h0 q.1
  have hs' : ∀ i (x : State A B), ‖stable q.1 i x‖ ≤ (k:ℝ)*‖x‖+M := by
    intro i x
    have h := (hs q.1 i).dist_le_mul x 0
    rw [dist_eq_norm,dist_zero_right] at h
    calc
      ‖stable q.1 i x‖ ≤ ‖stable q.1 i x-stable q.1 i 0‖+‖stable q.1 i 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (stable q.1 i x - stable q.1 i 0) (stable q.1 i 0)
      _ ≤ _ := add_le_add h (hM i).1
  have hu' : ∀ i (x : State A B), ‖unstable q.1 i x‖ ≤ (k:ℝ)*‖x‖+M := by
    intro i x
    have h := (hu q.1 i).dist_le_mul x 0
    rw [dist_eq_norm,dist_zero_right] at h
    calc
      ‖unstable q.1 i x‖ ≤ ‖unstable q.1 i x-unstable q.1 i 0‖+‖unstable q.1 i 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (unstable q.1 i x - unstable q.1 i 0) (unstable q.1 i 0)
      _ ≤ _ := add_le_add h (hM i).2
  refine ⟨max ‖boundary q.1‖ ((k:ℝ)*‖q.2‖+M),?_⟩
  intro i
  rw [stencil_apply]
  cases i with
  | zero =>
    simp only [crossStencil,Prod.norm_def]
    exact max_le (le_max_left _ _) (((hu' 0 _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (cross_norm_bound q.2 0 1) k.coe_nonneg) M)).trans
      (le_max_right _ _))
  | succ n =>
    simp only [crossStencil,Prod.norm_def, Nat.succ_sub_one]
    exact max_le
      (((hs' n _).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (cross_norm_bound q.2 n (n+1)) k.coe_nonneg) M)).trans (le_max_right _ _))
      (((hu' (n+1) _).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (cross_norm_bound q.2 (n+1) (n+2)) k.coe_nonneg) M)).trans (le_max_right _ _))

private theorem cross_dist_bound (z w : Seq (State A B)) (i j : ℕ) :
    dist ((z i).1,(z j).2) ((w i).1,(w j).2) ≤ dist z w := by
  have hi : dist (z i) (w i) ≤ dist z w := BoundedContinuousFunction.dist_coe_le_dist i
  have hj : dist (z j) (w j) ≤ dist z w := BoundedContinuousFunction.dist_coe_le_dist j
  rw [Prod.dist_eq] at hi hj ⊢
  exact max_le ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hj)

/-- This is the actual sequence operator's contraction estimate. -/
theorem update_lip (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (hbounded : ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M)
    (k : NNReal) (hs : ∀ t i, LipschitzWith k (stable t i))
    (hu : ∀ t i, LipschitzWith k (unstable t i)) (t : ℝ) :
    LipschitzWith k (fun z => update stable unstable boundary hbounded (t,z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro i
  simp only [update_apply,stencil_apply]
  cases i with
  | zero =>
    simp only [crossStencil,Prod.dist_eq,dist_self]
    exact max_le (by positivity) (((hu t 0).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (cross_dist_bound z w 0 1) k.coe_nonneg))
  | succ n =>
    simp only [crossStencil,Prod.dist_eq,Nat.succ_sub_one]
    exact max_le
      (((hs t n).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (cross_dist_bound z w n (n+1)) k.coe_nonneg))
      (((hu t (n+1)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (cross_dist_bound z w (n+1) (n+2)) k.coe_nonneg))

/-- Construct the entire ambient coded orbit, not an assumed curve. -/
noncomputable def code (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (hbounded : ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M)
    (k : NNReal) (hk : k < 1) (hs : ∀ t i, LipschitzWith k (stable t i))
    (hu : ∀ t i, LipschitzWith k (unstable t i)) (t : ℝ) : Seq (State A B) :=
  ContractingWith.fixedPoint (fun z => update stable unstable boundary hbounded (t,z))
    ⟨hk,update_lip stable unstable boundary hbounded k hs hu t⟩

theorem code_fixed (stable : ℝ → ℕ → State A B → A)
    (unstable : ℝ → ℕ → State A B → B) (boundary : ℝ → A)
    (hbounded : ∀ q : Domain (State A B), ∃ M : ℝ, ∀ i,
      ‖crossStencil stable unstable boundary i (stencil i q)‖ ≤ M)
    (k : NNReal) (hk : k < 1) (hs : ∀ t i, LipschitzWith k (stable t i))
    (hu : ∀ t i, LipschitzWith k (unstable t i)) (t : ℝ) :
    update stable unstable boundary hbounded (t,code stable unstable boundary hbounded k hk hs hu t) =
      code stable unstable boundary hbounded k hk hs hu t :=
  (show ContractingWith k (fun z => update stable unstable boundary hbounded (t,z)) from
    ⟨hk,update_lip stable unstable boundary hbounded k hs hu t⟩).fixedPoint_isFixedPt

end AmbientCrossUpdate
