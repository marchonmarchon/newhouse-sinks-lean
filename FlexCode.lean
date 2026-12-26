import DynamicalCantor

/-! # Binary codes and uniform distortion under prepending words -/
noncomputable section
namespace LinkedHorseshoe.Flex
open Set

abbrev Code := ℕ → Bool

def cons (b : Bool) (s : Code) : Code
  | 0 => b
  | n+1 => s n

def push : List Bool → Code → Code
  | [],s => s
  | b::w,s => cons b (push w s)

def zeros : Code := fun _ => false
def ones : Code := fun _ => true
def tail (s : Code) : Code := fun n => s (n+1)

theorem cons_tail (s : Code) : cons (s 0) (tail s) = s := by
  funext n
  cases n <;> rfl

theorem cons_zeros : cons false zeros = zeros := by
  funext n
  cases n <;> rfl

theorem cons_ones : cons true ones = ones := by
  funext n
  cases n <;> rfl

theorem push_append (w v : List Bool) (s : Code) : push (w ++ v) s = push w (push v s) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [push,ih]

theorem push_agree (w : List Bool) (s t : Code) :
    ∀ i < w.length, push w s i = push w t i := by
  induction w with
  | nil => simp
  | cons b w ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem push_tail (w : List Bool) (s : Code) (i : ℕ) :
    push w s (i+w.length) = s i := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem decompose (n : ℕ) (s : Code) :
    ∃ w : List Bool, w.length = n ∧ ∃ t, s = push w t := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl,s,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,t,ht⟩ := ih (tail s)
    exact ⟨s 0::w,by simp [hw],t,by rw [push,← ht,cons_tail]⟩

theorem first_diff {s t : Code} (hne : s ≠ t) :
    ∃ w u v, s = push w u ∧ t = push w v ∧ u 0 ≠ v 0 := by
  obtain ⟨n,hn⟩ := Function.ne_iff.mp hne
  clear hne
  induction n generalizing s t with
  | zero => exact ⟨[],s,t,rfl,rfl,hn⟩
  | succ n ih =>
    by_cases he : s 0 = t 0
    · obtain ⟨w,u,v,hu,hv,h⟩ := ih (s := tail s) (t := tail t) hn
      exact ⟨s 0::w,u,v,by rw [push,← hu,cons_tail],by rw [push,← hv,he,cons_tail],h⟩
    · exact ⟨[],s,t,rfl,rfl,he⟩

/-- The inner edges control the actual widths of the first two cylinders. -/
structure Control (ρ : ℝ) (L : Code → ℝ) : Prop where
  rate : ρ = 1/3 ∨ ρ = 2/5
  shrink : ∀ (n : ℕ) (s t : Code), (∀ i < n, s i = t i) → |L s-L t| ≤ 2*(1/2)^n
  order : ∀ w s t, L s < L t → L (push w s) < L (push w t)
  distortion : ∀ w s t u v, L s < L t → L u < L v →
    (L (push w t)-L (push w s))*(L v-L u) ≤
      (21/20)*(L (push w v)-L (push w u))*(L t-L s)
  left : ∀ s, L (cons false s) ∈ Icc (-1/1000) (ρ+1/1000)
  right : ∀ s, L (cons true s) ∈ Icc (1-ρ-1/1000) (1+1/1000)
  low : L zeros ≤ 1/1000
  high : 999/1000 ≤ L ones
  left_end : ρ-1/1000 ≤ L (cons false ones)
  right_end : L (cons true zeros) ≤ 1-ρ+1/1000

end LinkedHorseshoe.Flex
