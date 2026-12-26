import FlexPlaques
import FlexSlopes

/-!
# Locating the first cylinders from the strip equations

Each branch is close to an affine contraction in the unstable input
coordinate. We propagate the endpoint bounds along constant codes and
use the actual next base to estimate both inner edges. The same argument
works in the two time directions.
-/

noncomputable section
namespace LinkedHorseshoe.Flex
open Set QuadraticBirth Newhouse CrossHorseshoe

structure Placement (C : System) (ρ : ℝ) : Prop where
  rate : ρ = 1/3 ∨ ρ = 2/5
  place : ∀ b (a y : I), |(C.unstable b (a,y)).val -
    ((if b then 1-ρ else 0) + ρ*y.val)| ≤ 1/100000

namespace Placement
variable {C : System} {ρ : ℝ} (D : Placement C ρ)
include D

theorem first (s : Code) (a : I) (n : ℕ) :
    |(C.forwardCode s a n).2.val - ((if s n then 1-ρ else 0) +
      ρ*(C.forwardCode s a (n+1)).2.val)| ≤ 1/100000 := by
  rw [(C.forward_equations s a n).2]
  exact D.place _ _ _

theorem outer (s : Code) (a : I) (n : ℕ) :
    (C.forwardCode s a n).2.val ∈
      Icc ((if s n then 1-ρ else 0)-1/1000) ((if s n then 1-ρ else 0)+ρ+1/1000) := by
  have hb := abs_le.mp (D.first s a n)
  have hy : -1/10000 ≤ (C.forwardCode s a (n+1)).2.val ∧
      (C.forwardCode s a (n+1)).2.val ≤ 1+1/10000 := (C.forwardCode s a (n+1)).2.property
  rcases D.rate with rfl | rfl <;> constructor <;> linarith

/-- Codes in opposite strips have a uniformly separated ordinate,
even if their bases have moved independently. -/
theorem opposite (s t : Code) (a : I) (n : ℕ) (h : s n ≠ t n)
    (hlt : (C.forwardCode t a n).2.val < (C.forwardCode s a n).2.val) :
    19/100 ≤ (C.forwardCode s a n).2.val - (C.forwardCode t a n).2.val := by
  obtain ⟨hl,hu⟩ := D.outer s a n
  obtain ⟨hl',hu'⟩ := D.outer t a n
  cases hs : s n <;> cases ht : t n
  · exact False.elim (h (hs.trans ht.symm))
  · simp only [hs,ht,Bool.false_eq_true,↓reduceIte] at hu hl'
    rcases D.rate with rfl|rfl <;> linarith
  · simp only [hs,ht,Bool.false_eq_true,↓reduceIte] at hl hu'
    rcases D.rate with rfl|rfl <;> linarith
  · exact False.elim (h (hs.trans ht.symm))

/-- The tail label is evaluated at the new base of this same orbit. -/
theorem next (b : Bool) (s : Code) (a : I) :
    ∃ z : I, |leaf C (cons b s) a - ((if b then 1-ρ else 0) + ρ*leaf C s z)| ≤ 1/100000 := by
  have ht : dropWord (cons b s) 1 = s := by
    funext k
    change cons b s (1+k) = s k
    rw [Nat.add_comm]
    rfl
  have h := D.first (cons b s) a 0
  rw [show 0+1 = 1 by rfl,← C.leaf_tail (cons b s) a 1,ht] at h
  exact ⟨C.base (cons b s) a 1,h⟩

theorem constant_estimate (k : ℕ) (a : I) :
    leaf C zeros a ≤ 1/10000+(1/2)^k ∧ 1-leaf C ones a ≤ 1/10000+(1/2)^k := by
  induction k generalizing a with
  | zero =>
    have h₁ : leaf C zeros a ≤ 1+1/10000 := (C.stableLeaf zeros a).property.2
    have h₂ : -1/10000 ≤ leaf C ones a := (C.stableLeaf ones a).property.1
    rw [pow_zero]
    constructor <;> linarith
  | succ k ih =>
    obtain ⟨u,hu⟩ := D.next false zeros a
    obtain ⟨v,hv⟩ := D.next true ones a
    rw [cons_zeros] at hu
    rw [cons_ones] at hv
    have h₁ := (abs_le.mp hu).2
    have h₂ := (abs_le.mp hv).1
    simp only [Bool.false_eq_true,↓reduceIte] at h₁ h₂
    have h₃ := (ih u).1
    have h₄ := (ih v).2
    have h₅ : 0 ≤ (1/2:ℝ)^k := by positivity
    rw [pow_succ]
    rcases D.rate with rfl|rfl <;> constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

theorem endpoints (a : I) : leaf C zeros a ≤ 1/1000 ∧ 999/1000 ≤ leaf C ones a := by
  obtain ⟨hl,hr⟩ := D.constant_estimate 12 a
  constructor <;> norm_num at * <;> linarith

theorem inner (a : I) : ρ-1/1000 ≤ leaf C (cons false ones) a ∧
    leaf C (cons true zeros) a ≤ 1-ρ+1/1000 := by
  obtain ⟨z,hz⟩ := D.next false ones a
  obtain ⟨w,hw⟩ := D.next true zeros a
  have h₁ := (abs_le.mp hz).1
  have h₂ := (abs_le.mp hw).2
  simp only [Bool.false_eq_true,↓reduceIte] at h₁ h₂
  have h₃ := (D.endpoints z).2
  have h₄ := (D.endpoints w).1
  rcases D.rate with rfl|rfl <;> constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem control (a : I)
    (shrink : ∀ (n : ℕ) (s t : Code), (∀ i < n, s i = t i) →
      |leaf C s a-leaf C t a| ≤ 2*(1/2)^n)
    (order : ∀ w s t, leaf C s a < leaf C t a →
      leaf C (push w s) a < leaf C (push w t) a)
    (distortion : ∀ w s t u v, leaf C s a < leaf C t a → leaf C u a < leaf C v a →
      (leaf C (push w t) a-leaf C (push w s) a)*(leaf C v a-leaf C u a) ≤
      (21/20)*(leaf C (push w v) a-leaf C (push w u) a)*(leaf C t a-leaf C s a)) :
    Control ρ (fun s => leaf C s a) where
  rate := D.rate
  shrink := shrink
  order := order
  distortion := distortion
  left s := by
    have h := D.outer (cons false s) a 0
    change leaf C (cons false s) a ∈ Icc (0-1/1000) (0+ρ+1/1000) at h
    simpa only [zero_sub,zero_add,neg_div] using h
  right s := by
    have h := D.outer (cons true s) a 0
    change leaf C (cons true s) a ∈ Icc (1-ρ-1/1000) (1-ρ+ρ+1/1000) at h
    rwa [sub_add_cancel] at h
  low := (D.endpoints a).1
  high := (D.endpoints a).2
  left_end := (D.inner a).1
  right_end := (D.inner a).2

end Placement

theorem Good.placements {r : ℕ} {F : CrDiffeo r Plane} (G : Good F) :
    Placement G.C (2/5) ∧ Placement G.C.dual (1/3) := by
  refine ⟨⟨Or.inr rfl,?_⟩,⟨Or.inl rfl,?_⟩⟩
  · intro b a y
    have he : (if b then 1-(2/5:ℝ) else 0) = foot b := by cases b <;> norm_num [foot]
    rw [he]
    exact G.right b a y
  · intro b a y
    have he : (if b then 1-(1/3:ℝ) else 0) = side b := by cases b <;> norm_num [side]
    rw [he]
    exact G.left b y a

end LinkedHorseshoe.Flex
