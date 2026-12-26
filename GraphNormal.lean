import GraphHorizontal
import GraphProject

/-! # Transverse contraction estimates for invariant graphs -/
open QuadraticBirth Function
namespace Newhouse.Graph
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}

namespace Bounds
variable (H : Bounds F A L ε)
include H

/-- Along vertical vectors the entire differential comes from the error term. -/
theorem normal_bound (p : Plane × Y) (y : Y) :
    ‖fderiv ℝ (⇑F) p (0,y)‖ ≤ ε*‖y‖ := by
  have hF := F.regular.differentiable (by simpa using (show r ≠ 0 from Nat.ne_of_gt H.hr))
  have hA := A.regular.differentiable (by norm_num)
  have h := (hF p).hasFDerivAt.sub
    ((((hA p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))).prodMk
      (hasFDerivAt_const (0 : Y) p))
  have he : fderiv ℝ (err F A) p (0,y) = fderiv ℝ (⇑F) p (0,y) := by
    change HasFDerivAt (err F A) _ p at h
    rw [h.fderiv]
    simp
  rw [← he]
  exact (fderiv ℝ (err F A) p).le_of_opNorm_le_of_le (H.der p)
    (by simp [Prod.norm_def])

theorem normal_data {g : Plane → Y} {G : CrDiffeo 1 Plane} (hg : Admissible g)
    (hi : ∀ x, F (x,g x) = (G x,g (G x)))
    (hd : ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ 2*L) :
    ManifoldTarget.GraphLift.Data F G g (2*L) := by
  refine ⟨H.hr, hg.reg, hg.der, hi, by linarith [H.hL], hd, ?_⟩
  intro x y
  apply (H.normal_bound (x,g x) y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hL := H.pos
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [H.tight])

end Bounds
end Newhouse.Graph
