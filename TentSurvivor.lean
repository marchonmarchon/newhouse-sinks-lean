import NewhouseGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact near-critical tent-map survivor set in GTS (1993), p. 406,
with angles divided by π. The induced branches group a run of left
branches followed by a right branch. This treats the limiting map,
not its continuation as a smooth invariant lamination. -/
noncomputable section
namespace TentSurvivor
open Set NewhouseGap

def r (j : ℕ) : ℝ := (1/2)^j

theorem r_pos (j : ℕ) : 0 < r j := by unfold r; positivity

theorem r_succ (j : ℕ) : r (j+1) = r j/2 := by
  unfold r; rw [pow_succ]; ring

theorem r_antitone {i j : ℕ} (h : i ≤ j) : r j ≤ r i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => rw [r_succ]; linarith [r_pos j]

theorem r_le_one (j : ℕ) : r j ≤ 1 := by
  simpa [r] using r_antitone (show 0 ≤ j from Nat.zero_le j)

theorem r_mul_pow (j : ℕ) : r j * (2:ℝ)^j = 1 := by
  unfold r; rw [← mul_pow]; norm_num

variable (N : ℕ)

def a : ℝ := 2 / (4*(2:ℝ)^N-1)
def b : ℝ := 1-a N/2
def c : ℝ := 1-b N/2
def tau : ℝ := (2:ℝ)^N-1

theorem pow_ge_two (hN : 1 ≤ N) : (2:ℝ) ≤ 2^N := by
  cases N with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    linarith

theorem a_bounds (hN : 1 ≤ N) : 0 < a N ∧ a N ≤ 2/7 := by
  have h := pow_ge_two N hN
  have hd : 0 < 4*(2:ℝ)^N-1 := by linarith
  constructor
  · exact div_pos (by norm_num) hd
  · unfold a
    apply (div_le_iff₀ hd).mpr
    linarith

theorem c_bounds (hN : 1 ≤ N) : 1/2 < c N ∧ c N < b N ∧ b N < 1 := by
  obtain ⟨ha,hb⟩ := a_bounds N hN
  unfold c b
  exact ⟨by linarith,by linarith,by linarith⟩

theorem a_eq (hN : 1 ≤ N) : a N = r N*c N := by
  have h := pow_ge_two N hN
  have hd : 4*(2:ℝ)^N-1 ≠ 0 := by linarith
  have hp := r_mul_pow N
  unfold c b a
  field_simp [hd]; nlinarith [hp]

theorem tau_identity (hN : 1 ≤ N) : tau N * a N = b N-c N := by
  have h := pow_ge_two N hN
  have hd : 4*(2:ℝ)^N-1 ≠ 0 := by linarith
  have hv : (4*(2:ℝ)^N-1)*a N = 2 := by
    unfold a
    rw [mul_div_cancel₀ _ hd]
  unfold tau c b
  linarith only [hv]

def tent (x : ℝ) : ℝ := 2*min x (1-x)

theorem tent_left {x : ℝ} (h : x ≤ 1/2) : tent x = 2*x := by
  unfold tent; rw [min_eq_left (by linarith)]

theorem tent_right {x : ℝ} (h : 1/2 ≤ x) : tent x = 2*(1-x) := by
  unfold tent; rw [min_eq_right (by linarith)]

theorem tent_continuous : Continuous tent := by
  unfold tent
  exact continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))

def orbit : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => fun x => orbit n (tent x)

theorem orbit_continuous (n : ℕ) : Continuous (orbit n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp tent_continuous

def K : Set ℝ := {x | ∀ n : ℕ, orbit n x ∈ Icc (a N) (b N)}

theorem K_step {x : ℝ} : x ∈ K N ↔ x ∈ Icc (a N) (b N) ∧ tent x ∈ K N := by
  constructor
  · intro h
    exact ⟨h 0,fun n => h (n+1)⟩
  · rintro ⟨hx,ht⟩ n
    cases n with
    | zero => exact hx
    | succ n => exact ht n

theorem K_compact : IsCompact (K N) := by
  have he : K N = ⋂ n : ℕ, orbit n ⁻¹' Icc (a N) (b N) := by
    ext x; simp [K]
  have hc : IsClosed (K N) := by
    rw [he]; exact isClosed_iInter (fun n => isClosed_Icc.preimage (orbit_continuous n))
  exact isCompact_Icc.of_isClosed_subset hc (fun x hx => (K_step N).mp hx |>.1)

/-- Periodic boundary orbit: a → 2a → ... → c → b → a. -/
def boundary : Set ℝ := {x | (∃ j ≤ N, x = r j*c N) ∨ x = b N}

theorem boundary_inside (hN : 1 ≤ N) : boundary N ⊆ Icc (a N) (b N) := by
  intro x hx
  obtain ⟨hc,hcb,hb⟩ := c_bounds N hN
  have hcp : 0 < c N := by linarith
  have hA := a_eq N hN
  rcases hx with ⟨j,hj,rfl⟩ | rfl
  · exact ⟨by rw [hA]; exact mul_le_mul_of_nonneg_right (r_antitone hj) hcp.le,
      (mul_le_of_le_one_left hcp.le (r_le_one j)).trans hcb.le⟩
  · exact ⟨by rw [hA]; exact (mul_le_of_le_one_left hcp.le (r_le_one N)).trans hcb.le,le_rfl⟩

theorem boundary_forward (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ boundary N) : tent x ∈ boundary N := by
  obtain ⟨hc,hcb,hb⟩ := c_bounds N hN
  change (∃ j ≤ N, tent x = r j*c N) ∨ tent x = b N
  rcases hx with ⟨j,hj,rfl⟩ | rfl
  · cases j with
    | zero =>
      right
      rw [show r 0 = 1 by simp [r],one_mul,tent_right hc.le]; unfold c; ring
    | succ j =>
      left; refine ⟨j,by omega,?_⟩
      rw [r_succ,tent_left]
      · ring
      · have hh := mul_le_of_le_one_left (show 0 ≤ c N by linarith) (r_le_one j)
        nlinarith
  · left; refine ⟨N,le_rfl,?_⟩
    rw [tent_right (by linarith : 1/2 ≤ b N),← a_eq N hN]
    unfold b; ring

theorem boundary_survives (hN : 1 ≤ N) : boundary N ⊆ K N := by
  intro x hx n
  induction n generalizing x with
  | zero => exact boundary_inside N hN hx
  | succ n ih => exact ih (boundary_forward N hN hx)

theorem a_mem (hN : 1 ≤ N) : a N ∈ K N :=
  boundary_survives N hN (Or.inl ⟨N,le_rfl,a_eq N hN⟩)

theorem b_mem (hN : 1 ≤ N) : b N ∈ K N :=
  boundary_survives N hN (Or.inr rfl)

noncomputable def frame (hN : 1 ≤ N) : Frame where
  carrier := K N
  compact := K_compact N
  lo := a N
  hi := b N
  lo_mem := a_mem N hN
  hi_mem := b_mem N hN
  bounded := fun _ hx => (K_step N).mp hx |>.1

/-- f_j = left^j ∘ right, an orientation reversing contraction. -/
def branch (j : ℕ) (x : ℝ) : ℝ := r j*(1-x/2)
def lo (j : ℕ) : ℝ := r j*c N
def hi (j : ℕ) : ℝ := r j*b N

theorem branch_ends (j : ℕ) : branch j (b N) = lo N j ∧ branch j (a N) = hi N j := by
  exact ⟨rfl,rfl⟩

theorem branch_bounds (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ N) {x : ℝ} (hx : x ∈ K N) :
    branch j x ∈ Icc (a N) (b N) := by
  have hx' := (K_step N).mp hx |>.1
  have hmin : c N ≤ 1-x/2 := by unfold c; linarith [hx'.2]
  have hmax : 1-x/2 ≤ b N := by unfold b; linarith [hx'.1]
  have hc := (c_bounds N hN).1
  have hb : 0 ≤ b N := by linarith [(c_bounds N hN).2.1]
  unfold branch
  constructor
  · rw [a_eq N hN]
    exact (mul_le_mul_of_nonneg_right (r_antitone hj) (by linarith : 0 ≤ c N)).trans
      (mul_le_mul_of_nonneg_left hmin (r_pos j).le)
  · exact (mul_le_mul_of_nonneg_left hmax (r_pos j).le).trans
      (mul_le_of_le_one_left hb (r_le_one j))

theorem branch_mem (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ N) {x : ℝ} (hx : x ∈ K N) :
    branch j x ∈ K N := by
  induction j with
  | zero =>
    have h := branch_bounds N hN hj hx
    apply (K_step N).mpr
    refine ⟨h,?_⟩
    have hx' := (K_step N).mp hx |>.1
    have ht : tent (branch 0 x) = x := by
      have hb := (c_bounds N hN).2.2
      rw [tent_right]
      · norm_num [branch,r]; ring
      · norm_num [branch,r]; linarith [hx'.2]
    rwa [ht]
  | succ j ih =>
    apply (K_step N).mpr
    refine ⟨branch_bounds N hN hj hx,?_⟩
    have hb := branch_bounds N hN (show j ≤ N by omega) hx
    have ht : tent (branch (j+1) x) = branch j x := by
      unfold branch
      rw [r_succ,tent_left]
      · ring
      · have hb' := hb.2
        change r j*(1-x/2) ≤ b N at hb'
        linarith [hb',(c_bounds N hN).2.2]
    rw [ht]
    exact ih (by omega)

/-- Every survivor reaches the right half within N steps, giving an
induced inverse branch of length at most N+1. -/
theorem branch_cover (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ K N) :
    ∃ j ≤ N, ∃ y ∈ K N, x = branch j y := by
  classical
  have ha := (K_step N).mp hx |>.1.1
  have hc := (c_bounds N hN).1
  have hp : (2:ℝ)^N*a N = c N := by
    rw [a_eq N hN,← mul_assoc,mul_comm ((2:ℝ)^N) (r N),r_mul_pow,one_mul]
  have hreach : ∃ j : ℕ, 1/2 ≤ (2:ℝ)^j*x := by
    refine ⟨N,?_⟩
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)^N by positivity)
    linarith
  let j := Nat.find hreach
  have hj : j ≤ N := Nat.find_min' hreach (by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)^N by positivity)
    linarith)
  have hright : 1/2 ≤ (2:ℝ)^j*x := Nat.find_spec hreach
  have hleft : ∀ k < j, (2:ℝ)^k*x < 1/2 := by
    intro k hk; exact lt_of_not_ge (Nat.find_min hreach hk)
  have hs : ∀ k ≤ j, (2:ℝ)^k*x ∈ K N := by
    intro k hk
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have hprev := ih (by omega)
      have ht := (K_step N).mp hprev |>.2
      rw [tent_left (hleft k (by omega)).le] at ht
      rw [pow_succ]
      convert ht using 1; ring
  refine ⟨j,hj,tent ((2:ℝ)^j*x),(K_step N).mp (hs j le_rfl) |>.2,?_⟩
  unfold branch
  rw [tent_right hright]
  calc
    x = 1*x := by ring
    _ = (r j*(2:ℝ)^j)*x := by rw [r_mul_pow]
    _ = _ := by ring

/-- Exact finite IFS identity, with no dynamical Cantor-set assumption. -/
theorem induced_identity (hN : 1 ≤ N) :
    K N = ⋃ j : Fin (N+1), branch j.val '' K N := by
  ext x; constructor
  · intro hx
    obtain ⟨j,hj,y,hy,h⟩ := branch_cover N hN hx
    exact mem_iUnion.mpr ⟨⟨j,by omega⟩,⟨y,hy,h.symm⟩⟩
  · intro hx
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact branch_mem N hN (by have h := j.isLt; omega) hy

/-- The original two-interval survivor condition is equivalent to
survival in the hull: the central hole is exactly where the next
iterate exceeds the upper endpoint. -/
theorem survivor_two_intervals (hN : 1 ≤ N) (x : ℝ) :
    x ∈ K N ↔ ∀ n : ℕ, orbit n x ∈
      Icc (a N) (b N/2) ∪ Icc (c N) (b N) := by
  have hc := (c_bounds N hN).1
  have hcb := (c_bounds N hN).2.1
  have hb : 0 ≤ b N := by linarith
  constructor
  · intro hx n
    have hiter : orbit n x ∈ K N := by
      induction n generalizing x with
      | zero => exact hx
      | succ n ih => exact ih (tent x) ((K_step N).mp hx).2
    obtain ⟨hnow,hnext⟩ := (K_step N).mp hiter
    have ht := (K_step N).mp hnext |>.1.2
    by_cases hs : orbit n x ≤ 1/2
    · left; refine ⟨hnow.1,?_⟩; rw [tent_left hs] at ht; linarith
    · right; refine ⟨?_,hnow.2⟩
      rw [tent_right (by linarith : 1/2 ≤ orbit n x)] at ht
      unfold c; linarith
  · intro h n
    have h' := h n
    rcases h' with h' | h'
    · exact ⟨h'.1,by linarith [h'.2]⟩
    · refine ⟨?_,h'.2⟩
      have ha := a_eq N hN
      have hh := mul_le_of_le_one_left (by linarith : 0 ≤ c N) (r_le_one N)
      linarith [h'.1]

/-- The Chebyshev parameter of the quadratic map is conjugate to the
normalized tent map on [0,1] by y = -2 cos(π t). The algebraic
identity holds globally on the two indicated half-lines. -/
def cosineCoordinate (t : ℝ) : ℝ := -2*Real.cos (Real.pi*t)

theorem quadratic_tent_identity (t : ℝ) :
    2-(cosineCoordinate t)^2 = cosineCoordinate (tent t) := by
  have hdouble : 2-(cosineCoordinate t)^2 = -2*Real.cos (2*(Real.pi*t)) := by
    unfold cosineCoordinate
    rw [Real.cos_two_mul]
    ring
  rw [hdouble]
  unfold cosineCoordinate
  by_cases ht : t ≤ 1/2
  · rw [tent_left ht,show Real.pi*(2*t)=2*(Real.pi*t) by ring]
  · rw [tent_right (by linarith : 1/2 ≤ t)]
    rw [show Real.pi*(2*(1-t))=2*Real.pi-2*(Real.pi*t) by ring,
      Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
    ring

end TentSurvivor
