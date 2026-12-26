import PassRank
import LongExcursion

/-! # From a local saddle block to an isolated long passage -/

noncomputable section
open Function Filter Topology
namespace Newhouse.SaddleBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E × ℝ → E × ℝ} (H : SaddleBlock f)

theorem contract_first {n : ℕ} {z : E × ℝ} (h : Inside f n z) :
    ‖(f^[n] z).1‖ ≤ H.s ^ n * ‖z.1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact (H.axes (h n (Nat.le_succ _))).1.trans
      (mul_le_mul_of_nonneg_left (ih h.init) H.hs)

include H in
/-- The stable entrance coordinate separates every positive iterate
in the local box from the landing. This provides one fixed support
radius for perturbations as the passage length tends to infinity. -/
theorem passage_with_box [CompleteSpace E] (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha0 : a ≠ 0) :
    ∃ D : Passage f (a,0) (0,v) (ContinuousLinearMap.snd ℝ E ℝ) (0,1),
      ∀ n, Inside f n (D.x n) := by
  obtain ⟨p,hp,hentry,hexit,⟨P⟩⟩ := H.passages a v ha hv
  refine ⟨⟨p,hentry,hexit,?_,⟨(0,1),ContinuousLinearMap.snd ℝ E ℝ,rfl,rfl⟩,P⟩,fun n => (hp n).2.2⟩
  have hlt := mul_lt_of_lt_one_left (norm_pos_iff.mpr ha0) H.hl
  refine ⟨(‖a‖ - H.s * ‖a‖)/2, by linarith, Eventually.of_forall ?_⟩
  intro n j hj hjn
  have hin : Inside f j (p n) := fun i hi => (hp n).2.2 i (hi.trans hjn)
  have hs := H.contract_first hin
  rw [(hp n).1] at hs
  have hpow : H.s ^ j ≤ H.s := by
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      exact mul_le_of_le_one_left H.hs (pow_le_one₀ H.hs H.hl.le)
  have hsmall := hs.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  rw [dist_eq_norm,Prod.norm_def]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  change _ < ‖(f^[j] (p n)).1 - a‖
  rw [norm_sub_rev]
  linarith [norm_sub_norm_le a (f^[j] (p n)).1]

include H in
theorem passage [CompleteSpace E] (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha0 : a ≠ 0) :
    Nonempty (Passage f (a,0) (0,v) (ContinuousLinearMap.snd ℝ E ℝ) (0,1)) := by
  obtain ⟨D,_⟩ := H.passage_with_box a v ha hv ha0
  exact ⟨D⟩

end Newhouse.SaddleBlock

