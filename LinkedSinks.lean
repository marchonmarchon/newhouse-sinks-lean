import LinkedItinerary
import TangentCorrection

/-!
# Exact attracting cycles of the folded horseshoe

A word of length n specifies a periodic itinerary through the fold followed
by n visits to the two affine strips. At the center parameter the square of
the return derivative is exactly a scalar contraction. Every intermediate
point of the orbit is in the open unit square and avoids the center line of
the gate. This proves a least period of n+1.
-/
noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts
open ClassicalNewhouse1996

def center (w : List Bool) :=
  thirds.toBranches.word w.reverse (1/2) - fifths.toBranches.word w (1/2)

theorem return_square (n : ℕ) :
    ((linear n).comp gateD)^2 =
      (-(5/6:ℝ)^(n+1)) • ContinuousLinearMap.id ℝ Plane := by
  apply ContinuousLinearMap.ext
  intro z
  have h : (5/6:ℝ)^n = (1/3:ℝ)^n * (5/2:ℝ)^n := by
    rw [← mul_pow]
    norm_num
  rw [pow_two,pow_succ,h]
  change ((1/3:ℝ)^n * -(5/6*((5/2:ℝ)^n*z.1)),
      (5/2:ℝ)^n*((1/3:ℝ)^n * -(5/6*z.2))) =
    (-((1/3:ℝ)^n*(5/2:ℝ)^n*(5/6))*z.1,-((1/3:ℝ)^n*(5/2:ℝ)^n*(5/6))*z.2)
  apply Prod.ext <;> dsimp <;> ring

theorem center_sink (w : List Bool) :
    w.length+1 ∈ sinkPeriods square (family (center w)) := by
  let x := thirds.toBranches.word w.reverse (1/2)
  let y := fifths.toBranches.word w (1/2)
  let p : Plane := (x,1/2)
  let F : Plane → Plane := family (center w)
  have hx : x ∈ J := word_maps thirds w.reverse half
  have hp : p ∈ square := ⟨hx,half⟩
  have hf : F p = (1/2,y) := by
    have h := gate (x-y) x 0 (inside hx) (by norm_num)
    change family (x-y) (x,1/2) = (1/2,y)
    simpa using h
  obtain ⟨hval,hd,hvis⟩ := itinerary (center w) w half half
  have hfix : IsPeriodicPt F (w.length+1) p := by
    change F^[w.length+1] p = p
    rw [iterate_succ_apply,hf]
    exact hval
  have hh : HasFDerivAt (F^[w.length+1]) ((linear w.length).comp gateD) p := by
    rw [iterate_succ]
    apply HasFDerivAt.comp _ _ (gate_derivative (center w) hx)
    rw [show (family (center w)) (x,1/2) = _ from hf]
    exact hd
  have hsmall : ‖((linear w.length).comp gateD)^2‖ < 1 := by
    rw [return_square,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_eq_abs,
      abs_neg,abs_of_pos (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  have hs := Newhouse.sink_of_return_square (Nat.succ_pos _) hfix hh hsmall
  have hloc : orbitSet F p ⊆ square := by
    rintro _ ⟨j,rfl⟩
    change F^[j] p ∈ square
    rw [← hfix.iterate_mod_apply j]
    have hlt := Nat.mod_lt j (Nat.succ_pos w.length)
    generalize j % (w.length+1) = i at hlt ⊢
    cases i with
    | zero => exact hp
    | succ i =>
      rw [iterate_succ_apply,hf]
      exact (hvis i (Nat.lt_of_succ_lt_succ hlt)).1
  refine ⟨p,⟨hloc,hs.2⟩,?_⟩
  apply least_period_from_first_return F p _ (Nat.succ_pos _) hfix {z | z.2 = 1/2} rfl
  intro j hj hlt
  cases j with
  | zero => omega
  | succ j =>
    rw [iterate_succ_apply,hf]
    exact (hvis j (Nat.lt_of_succ_lt_succ hlt)).2

end LinkedHorseshoe
