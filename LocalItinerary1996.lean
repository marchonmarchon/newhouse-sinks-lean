import ClassicalNewhouse1996

/-! Local strip itinerary in an EXACT linearizing chart.  This file derives
local iterate identities and the no-early-return test from contraction and
expansion.  The finite global excursion and the existence of the chart
must be supplied separately.  It does not establish persistent tangencies. -/

noncomputable section
open Set Function ClassicalNewhouse1996
namespace LocalItinerary1996

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Phase (E : Type*) := E × ℝ

def rectangle (R U : ℝ) : Set (Phase E) :=
  {z | ‖z.1‖ ≤ R ∧ |z.2| ≤ U}

def localPoint (S : E →L[ℝ] E) (γ : ℝ) (z : Phase E) (j : ℕ) : Phase E :=
  (((fun x : E => S x)^[j]) z.1, γ^j * z.2)

lemma localPoint_zero (S : E →L[ℝ] E) (γ : ℝ) (z : Phase E) :
    localPoint S γ z 0 = z := by
  simp [localPoint]

lemma localPoint_succ (S : E →L[ℝ] E) (γ : ℝ) (z : Phase E) (j : ℕ) :
    localPoint S γ z (j+1) = (S (localPoint S γ z j).1, γ * (localPoint S γ z j).2) := by
  apply Prod.ext
  · simp [localPoint, Function.iterate_succ_apply']
  · simp [localPoint, pow_succ]
    ring

/-- Stable component estimate for every finite iterate. -/
lemma stable_bound (S : E →L[ℝ] E) (s γ : ℝ)
    (hs : 0 ≤ s) (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (z : Phase E) (j : ℕ) : ‖(localPoint S γ z j).1‖ ≤ s^j * ‖z.1‖ := by
  induction j with
  | zero => simp [localPoint]
  | succ j ih =>
    rw [localPoint_succ]
    change ‖S (localPoint S γ z j).1‖ ≤ s^(j+1) * ‖z.1‖
    calc
      _ ≤ s * ‖(localPoint S γ z j).1‖ := hS _
      _ ≤ s * (s^j * ‖z.1‖) := mul_le_mul_of_nonneg_left ih hs
      _ = s^(j+1) * ‖z.1‖ := by rw [pow_succ]; ring

lemma stable_nonincrease (S : E →L[ℝ] E) (s γ : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (z : Phase E) (j : ℕ) : ‖(localPoint S γ z j).1‖ ≤ ‖z.1‖ := by
  have hpow : s^j ≤ 1 := pow_le_one₀ hs hs1
  calc
    _ ≤ s^j * ‖z.1‖ := stable_bound S s γ hs hS z j
    _ ≤ 1 * ‖z.1‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = _ := one_mul _

lemma stable_after_first (S : E →L[ℝ] E) (s γ : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (z : Phase E) (j : ℕ) (hj : 0 < j) : ‖(localPoint S γ z j).1‖ ≤ s * ‖z.1‖ := by
  cases j with
  | zero => omega
  | succ k =>
    rw [localPoint_succ]
    change ‖S (localPoint S γ z k).1‖ ≤ s * ‖z.1‖
    exact (hS _).trans (mul_le_mul_of_nonneg_left
      (stable_nonincrease S s γ hs hs1 hS z k) hs)

/-- Works for either sign of the unstable multiplier. -/
lemma unstable_bound (S : E →L[ℝ] E) (γ : ℝ) (hγ : 1 ≤ |γ|)
    (z : Phase E) (j n : ℕ) (hj : j ≤ n) :
    |(localPoint S γ z j).2| ≤ |(localPoint S γ z n).2| := by
  change |γ^j * z.2| ≤ |γ^n * z.2|
  simp only [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ hj) (abs_nonneg _)

/-- Endpoint bounds imply all intermediate local points stay in the chart. -/
lemma localPoint_mem (S : E →L[ℝ] E) (s γ R U : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 1 ≤ |γ|)
    (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (z : Phase E) (n j : ℕ) (hj : j ≤ n)
    (hz : ‖z.1‖ ≤ R) (hend : |(localPoint S γ z n).2| ≤ U) :
    localPoint S γ z j ∈ rectangle R U := by
  exact ⟨(stable_nonincrease S s γ hs hs1 hS z j).trans hz,
    (unstable_bound S γ hγ z j n hj).trans hend⟩

/-- The map need only be linear ON the rectangle, not globally. -/
lemma actual_local_iterate (f : Phase E → Phase E)
    (S : E →L[ℝ] E) (s γ R U : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 1 ≤ |γ|)
    (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (hf : ∀ p ∈ rectangle R U, f p = (S p.1, γ*p.2))
    (z : Phase E) (n : ℕ) (hz : ‖z.1‖ ≤ R)
    (hend : |(localPoint S γ z n).2| ≤ U) :
    ∀ j ≤ n, (f^[j]) z = localPoint S γ z j := by
  intro j
  induction j with
  | zero => intro _; simpa using (localPoint_zero S γ z).symm
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := by omega
    rw [Function.iterate_succ_apply', ih hj', localPoint_succ]
    exact hf _ (localPoint_mem S s γ R U hs hs1 hγ hS z n j hj' hz hend)

/-- Once a stable marker has been left, it is never revisited during
    the local portion of a sufficiently separated strip. -/
lemma local_marker_excluded (S : E →L[ℝ] E) (s γ c : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hS : ∀ x : E, ‖S x‖ ≤ s*‖x‖)
    (C : Set (Phase E)) (hC : ∀ p ∈ C, c ≤ ‖p.1‖)
    (z : Phase E) (hsep : s*‖z.1‖ < c) (j : ℕ) (hj : 0 < j) :
    localPoint S γ z j ∉ C := by
  intro hmem
  exact (not_lt_of_ge (hC _ hmem))
    ((stable_after_first S s γ hs hs1 hS z j hj).trans_lt hsep)

/-- A nonzero incoming stable coordinate permits a marker separated
    from every positive local iterate.  The constants do not depend on n. -/
lemma marker_margin (s q : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < q-ε ∧ s*(q+ε) < q-ε := by
  let ε : ℝ := (1-s)*q/4
  have he : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos (sub_pos.mpr hs1) hq) (by norm_num)
  have hqε : ε < q := by
    dsimp [ε]
    nlinarith [mul_nonneg hs hq.le]
  have h1 : s*ε ≤ ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) he.le]
  refine ⟨ε, he, sub_pos.mpr hqε, ?_⟩
  have heq : 4*ε = (1-s)*q := by dsimp [ε]; ring
  nlinarith

omit [NormedSpace ℝ E] in
/-- Uniform first-return marker for a whole incoming neighborhood. -/
lemma marker_of_near_Q (s : ℝ) (Q : E) (hs : 0 ≤ s) (hs1 : s < 1)
    (hQ : Q ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ x : E, ‖x-Q‖ ≤ ε → c ≤ ‖x‖ ∧ s*‖x‖ < c := by
  obtain ⟨ε, hε, hc, hsep⟩ := marker_margin s ‖Q‖ hs hs1 (norm_pos_iff.mpr hQ)
  refine ⟨ε, ‖Q‖-ε, hε, hc, ?_⟩
  intro x hx
  have hupper : ‖x‖ ≤ ‖Q‖+ε := by
    have heq : Q+(x-Q)=x := by abel
    calc
      ‖x‖ = ‖Q+(x-Q)‖ := congrArg norm heq.symm
      _ ≤ ‖Q‖+‖x-Q‖ := norm_add_le _ _
      _ ≤ ‖Q‖+ε := by linarith
  have hlower : ‖Q‖ ≤ ‖x‖+ε := by
    have heq : x+(Q-x)=Q := by abel
    calc
      ‖Q‖ = ‖x+(Q-x)‖ := congrArg norm heq.symm
      _ ≤ ‖x‖+‖Q-x‖ := norm_add_le _ _
      _ ≤ ‖x‖+ε := by rw [norm_sub_rev]; linarith
  exact ⟨by linarith, (mul_le_mul_of_nonneg_left hupper hs).trans_lt hsep⟩

/-- A periodic orbit is localized if its first full period is localized. -/
lemma localized_of_finite_itinerary {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → X) (U : Set X)
    (x : X) (n : ℕ) (hn : 0 < n) (hper : (f^[n]) x = x)
    (hshort : ∀ j < n, (f^[j]) x ∈ U) : orbitSet f x ⊆ U := by
  intro y hy
  obtain ⟨j, rfl⟩ := hy
  change f^[j] x ∈ U
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < n
    · exact hshort j hj
    · have heq : j-n+n=j := by omega
      have hlt : j-n<j := by omega
      have hsplit : (f^[j]) x = (f^[j-n]) x := by
        calc
          (f^[j]) x = (f^[j-n+n]) x := congrArg (fun m : ℕ => (f^[m]) x) heq.symm
          _ = (f^[j-n]) ((f^[n]) x) := Function.iterate_add_apply f _ _ _
          _ = (f^[j-n]) x := by rw [hper]
      rw [hsplit]
      exact ih (j-n) hlt

/-- Complete itinerary and period bridge.  The finite excursion begins
    at the explicit exit point.  The local chart and stable marker bounds
    eliminate the need to assume no early return for all n+k steps. -/
theorem localized_first_return (f : Phase E → Phase E)
    (S : E →L[ℝ] E) (s γ R U c : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 1 ≤ |γ|)
    (hS : ∀ x : E, ‖S x‖ ≤ s * ‖x‖)
    (hf : ∀ p ∈ rectangle R U, f p = (S p.1, γ*p.2))
    (Ω C : Set (Phase E)) (hΩ : rectangle R U ⊆ Ω)
    (hC : ∀ p ∈ C, c ≤ ‖p.1‖)
    (z : Phase E) (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hz : ‖z.1‖ ≤ R) (hend : |(localPoint S γ z n).2| ≤ U)
    (hzC : z ∈ C) (hsep : s*‖z.1‖ < c)
    (hreturn : (f^[k]) (localPoint S γ z n) = z)
    (hexc : ∀ j < k, (f^[j]) (localPoint S γ z n) ∈ Ω)
    (havoid : ∀ j < k, (f^[j]) (localPoint S γ z n) ∉ C) :
    (f^[n+k]) z = z ∧ orbitSet f z ⊆ Ω ∧
      Function.minimalPeriod f z = n+k := by
  have hlocal := actual_local_iterate f S s γ R U hs hs1 hγ hS hf z n hz hend
  have hsplit (j : ℕ) : (f^[n+j]) z = (f^[j]) (localPoint S γ z n) := by
    rw [Nat.add_comm n j, Function.iterate_add_apply, hlocal n (le_refl n)]
  have hper : (f^[n+k]) z = z := (hsplit k).trans hreturn
  have hpos : 0 < n+k := by omega
  refine ⟨hper, localized_of_finite_itinerary f Ω z (n+k) hpos hper ?_, ?_⟩
  · intro j hj
    by_cases h : j < n
    · rw [hlocal j (le_of_lt h)]
      exact hΩ (localPoint_mem S s γ R U hs hs1 hγ hS z n j (le_of_lt h) hz hend)
    · have heq : j=n+(j-n) := by omega
      have hj' : j-n<k := by omega
      have heq' : (f^[j]) z = (f^[j-n]) (localPoint S γ z n) :=
        (congrArg (fun m : ℕ => (f^[m]) z) heq).trans (hsplit _)
      rw [heq']
      exact hexc _ hj'
  · apply least_period_from_first_return f z (n+k) hpos hper C hzC
    intro j hj0 hj
    by_cases h : j < n
    · rw [hlocal j (le_of_lt h)]
      exact local_marker_excluded S s γ c hs hs1 hS C hC z hsep j hj0
    · have heq : j=n+(j-n) := by omega
      have hj' : j-n<k := by omega
      have heq' : (f^[j]) z = (f^[j-n]) (localPoint S γ z n) :=
        (congrArg (fun m : ℕ => (f^[m]) z) heq).trans (hsplit _)
      rw [heq']
      exact havoid _ hj'

end LocalItinerary1996

