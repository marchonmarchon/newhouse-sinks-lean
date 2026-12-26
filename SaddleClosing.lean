import Closing
import SaddlePassage

/-! # A dissipative homoclinic loop creates sinks by local perturbations

The local dynamics can be nonlinear. A fixed point is in straightened
coordinates in a unit box. The local derivative bounds and invariance
of the axes are imposed only in the box. Outside it we use the actual
iterate of the same diffeomorphism. Its order of tangency need not be two.
-/
noncomputable section
open Filter Topology Function ClassicalNewhouse1996 Set Metric LocalPerturbation
open scoped ContDiff
namespace Newhouse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SaddleLoop (f : E × ℝ → E × ℝ) where
  block : SaddleBlock f
  a : E
  v : ℝ
  k : ℕ
  a_bound : ‖a‖ ≤ 1
  v_bound : ‖v‖ ≤ 1
  off : a ≠ 0
  positive : 0 < k
  lands : f^[k] (0,v) = (a,0)
  tangent : (fderiv ℝ (f^[k]) (0,v) (0,1)).2 = 0

namespace SaddleLoop
variable {g : E × ℝ → E × ℝ} (A : SaddleLoop g)

theorem stable (j : ℕ) :
    ‖g^[j] (A.a,0)‖ ≤ 1 ∧ (g^[j] (A.a,0)).2 = 0 ∧
    ‖(g^[j] (A.a,0)).1‖ ≤ ‖A.a‖ := by
  induction j with
  | zero =>
    simp [Prod.norm_def,A.a_bound]
  | succ j ih =>
    rw [iterate_succ_apply']
    have hb := (A.block.axes ih.1).1.trans
      (mul_le_of_le_one_left (norm_nonneg _) A.block.hl.le)
    have hz : (g (g^[j] (A.a,0))).2 = 0 := by
      have hp : g^[j] (A.a,0) = ((g^[j] (A.a,0)).1, 0) := Prod.ext rfl ih.2.1
      rw [hp]
      exact A.block.yaxis _ (ih.2.2.trans A.a_bound)
    refine ⟨?_,hz,hb.trans ih.2.2⟩
    rw [Prod.norm_def,hz,norm_zero]
    exact max_le ((hb.trans ih.2.2).trans A.a_bound) zero_le_one

theorem misses (j : ℕ) (hj : j < A.k) : g^[j] (0,A.v) ≠ (A.a,0) := by
  intro he
  have h : g^[A.k-j] (A.a,0) = (A.a,0) := by
    rw [← he, ← iterate_add_apply, Nat.sub_add_cancel hj.le,A.lands,he]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show A.k-j ≠ 0 by omega)
  rw [hi,iterate_succ_apply'] at h
  have hl := (A.block.axes (A.stable i).1).1.trans
    (mul_le_mul_of_nonneg_left (A.stable i).2.2 A.block.hs)
  rw [h] at hl
  exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_pos_iff.mpr A.off) A.block.hl)

variable [FiniteDimensional ℝ E] {f : (E × ℝ) ≃ₜ (E × ℝ)} (D : SaddleLoop f)

/-- The support is chosen once, before the period. The original orbit
is unchanged until the very last landing. -/
theorem closes (hf : ContDiff ℝ 1 f) (hi : ContDiff ℝ 1 f.symm) :
    ∃ (χ : ContDiffBump (D.a,(0:ℝ))) (b : ℕ → Param (E × ℝ)) (x : ℕ → E × ℝ),
      Tendsto b atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 (D.a,0)) ∧
      ∀ᶠ n in atTop, LocalSink univ (shift χ (b n) ∘ f) (x n) ∧
        minimalPeriod (shift χ (b n) ∘ f) (x n) = n+D.k := by
  obtain ⟨P⟩ := D.block.passage D.a D.v D.a_bound D.v_bound D.off
  obtain ⟨χ,b,hb,hs⟩ := P.closing hf hi D.positive D.lands D.misses D.tangent
  exact ⟨χ,b,P.x,hb,P.entry,hs⟩

end SaddleLoop
end Newhouse
