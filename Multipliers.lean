import ClassicalNewhouse1996
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# Complex multipliers of the actual least return

The real and imaginary parts of an eigenvector give two real vectors.
The unit complex disk parametrizes a compact ellipse, possibly a segment.
An eigenvalue of modulus at least one would map that ellipse over itself,
contradicting contraction in the tangent chart. This proof works for
arbitrary real Banach spaces and makes no assertion about continuous spectrum.
-/
noncomputable section
open Set Function ClassicalNewhouse1996 Metric

namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The complex eigenvector equation D(u+i v) = λ(u+i v), split into
two real equations. This includes real eigenvalues with v = 0. -/
def Multiplier (D : X →L[ℝ] X) (mu : ℂ) : Prop :=
  ∃ u v : X, (u ≠ 0 ∨ v ≠ 0) ∧
    D u = mu.re • u - mu.im • v ∧ D v = mu.im • u + mu.re • v

theorem Multiplier.stable {D L : X →L[ℝ] X} {mu : ℂ}
    (h : Multiplier D mu) (k : ℕ) (e : X ≃L[ℝ] X)
    (he : ∀ x, e ((D^k) x) = L (e x)) (hL : ‖L‖ < 1) : ‖mu‖ < 1 := by
  obtain ⟨u,v,hne,hu,hv⟩ := h
  let g := fun z : ℂ => z.re • u - z.im • v
  have hc : Continuous (fun z : ℂ => ‖e (g z)‖) :=
    (e.continuous.comp ((Complex.continuous_re.smul continuous_const).sub
      (Complex.continuous_im.smul continuous_const))).norm
  have hD : ∀ z, D (g z) = g (mu*z) := by
    intro z
    simp only [g,map_sub,map_smul,hu,hv,Complex.mul_re,Complex.mul_im]
    module
  have hpow (j : ℕ) (z : ℂ) : (D^j) (g z) = g (mu^j*z) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' D]
      change D ((D^j) (g z)) = _
      rw [ih,hD,pow_succ' mu,mul_assoc]
  let B := closedBall (0 : ℂ) 1
  have h1 : (1 : ℂ) ∈ B := by simp [B]
  have hi : Complex.I ∈ B := by simp [B]
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨1,h1⟩ hc.continuousOn
  have hbound (z : ℂ) (hz : z ∈ B) : ‖e (g z)‖ ≤ ‖e (g w)‖ :=
    isMaxOn_iff.mp hmax z hz
  have hp : 0 < ‖e (g w)‖ := by
    rcases hne with h | h
    · exact lt_of_lt_of_le (norm_pos_iff.mpr (by simpa [g] using h : e (g 1) ≠ 0)) (hbound 1 h1)
    · exact lt_of_lt_of_le (norm_pos_iff.mpr (by simpa [g] using h : e (g Complex.I) ≠ 0))
        (hbound Complex.I hi)
  by_contra! habs
  have hl : 1 ≤ ‖mu^k‖ := by rw [norm_pow]; exact one_le_pow₀ habs
  have hn : mu^k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hl)
  have hpre : w / mu^k ∈ B := by
    rw [mem_closedBall,dist_zero_right,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_mul]
    exact le_trans (by simpa [B] using hw : ‖w‖ ≤ 1) hl
  have hmap := he (g (w / mu^k))
  rw [hpow,mul_div_cancel₀ _ hn] at hmap
  have hlt : ‖e (g w)‖ < ‖e (g w)‖ := calc
    _ = ‖L (e (g (w / mu^k)))‖ := congrArg norm hmap
    _ ≤ ‖L‖ * ‖e (g (w / mu^k))‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ‖e (g w)‖ :=
      mul_le_mul_of_nonneg_left (hbound _ hpre) (norm_nonneg _)
    _ < ‖e (g w)‖ := mul_lt_of_lt_one_left hp hL
  exact hlt.false

/-- Spectral stability for the least-period derivative, even when only
a higher return was used as the contraction witness. -/
theorem least_return_stable {f : X → X} {U : Set X} {x : X}
    (hs : LocalSink U f x)
    (hd : DifferentiableAt ℝ (f^[minimalPeriod f x]) x)
    {mu : ℂ} (hm : Multiplier (fderiv ℝ (f^[minimalPeriod f x]) x) mu) :
    ‖mu‖ < 1 := by
  obtain ⟨_,n,e,o,z,L,_,rfl,hperiod,hder,hsmall⟩ := hs
  let x := o + e.symm z
  let m := minimalPeriod f x
  let D := fderiv ℝ (f^[m]) x
  obtain ⟨k,hk⟩ := hperiod.minimalPeriod_dvd
  have ha : HasFDerivAt (f^[n]) (D^k) x := by
    rw [hk,iterate_mul]
    exact hd.hasFDerivAt.iterate (isPeriodicPt_minimalPeriod f x).eq k
  have hin : HasFDerivAt (fun w => o + e.symm w) (e.symm : X →L[ℝ] X) z :=
    (e.symm : X →L[ℝ] X).hasFDerivAt.const_add o
  have hout : HasFDerivAt (chartReturn f n e o)
      ((e : X →L[ℝ] X).comp ((D^k).comp (e.symm : X →L[ℝ] X))) z :=
    (e : X →L[ℝ] X).hasFDerivAt.comp z ((ha.comp z hin).sub_const o)
  have he := hout.unique hder
  apply hm.stable k e _ hsmall
  intro y
  have ht := congrArg (fun T : X →L[ℝ] X => T (e y)) he
  simpa using ht

/-- A differentiable map satisfies the derivative-existence premise. -/
theorem all_multipliers_stable {f : X → X} {U : Set X} {x : X}
    (hf : Differentiable ℝ f) (hs : LocalSink U f x)
    {mu : ℂ} (hm : Multiplier (fderiv ℝ (f^[minimalPeriod f x]) x) mu) :
    ‖mu‖ < 1 :=
  least_return_stable hs (hf.iterate _ x) hm

end Newhouse
