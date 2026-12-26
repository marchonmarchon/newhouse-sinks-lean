import QuadraticBirth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An explicit smooth diffeomorphism family with a homoclinic unfolding

The linear saddle (x/4,2y) is followed by four global shears. The shears
act trivially on the image of the local strip. On the outgoing strip
they first move the image to the right, then up, then rotate the local
coordinates and add the fold. Each inverse simply subtracts the same
shear profile. We prove joint smoothness, including for the inverse,
and show that the exact model and sink-window theorems apply.

The resulting family exhibits sink birth, without a claim that the sinks
from different windows coexist.
-/

noncomputable section
open Filter Topology Set ClassicalNewhouse1996
namespace QuadraticBirth

private def saddle : Plane ≃ Plane where
  toFun p := (p.1/4,2*p.2)
  invFun p := (4*p.1,p.2/2)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv p := by apply Prod.ext <;> dsimp <;> ring

private def horizontal (s : ℝ → ℝ) : Plane ≃ Plane where
  toFun p := (p.1+s p.2,p.2)
  invFun p := (p.1-s p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

private def vertical (s : ℝ → ℝ) : Plane ≃ Plane where
  toFun p := (p.1,p.2+s p.1)
  invFun p := (p.1,p.2-s p.1)
  left_inv p := by simp
  right_inv p := by simp

private def shift₁ (y : ℝ) := Real.smoothTransition (4*y-6) * (1+(y-2)/8)
private def shift₂ (x : ℝ) := Real.smoothTransition (4*x-2) * (2-8*(x-1))
private def shift₃ (y : ℝ) := Real.smoothTransition (4*y-6) * ((y-4)/8)
private def shift₄ (μ x : ℝ) := Real.smoothTransition (4*x-2) * (μ-4-16*(x-1)^2)

def smoothFamily (μ : ℝ) : Plane ≃ Plane :=
  (((saddle.trans (horizontal shift₁)).trans (vertical shift₂)).trans
    (horizontal shift₃)).trans (vertical (shift₄ μ))

private theorem smooth_apply (μ x y : ℝ) :
    smoothFamily μ (x,y) =
      let X := x/4+shift₁ (2*y)
      let Y := 2*y+shift₂ X
      let X' := X+shift₃ Y
      (X',Y+shift₄ μ X') := rfl

theorem smooth_model (μ : ℝ) : Model (smoothFamily μ) (1/4) 2 (-2) μ where
  linear x y hx hy := by
    have hz : Real.smoothTransition (4*(2*y)-6) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.mp hy).2])
    have hw : Real.smoothTransition (4*(x/4)-2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.mp hx).2])
    simp only [smooth_apply,shift₁,shift₂,shift₃,shift₄,hz,hw,zero_mul,add_zero]
    apply Prod.ext <;> dsimp
    ring
  fold x y hx hy := by
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have h₁ : x/4+shift₁ (2*y) = x/4+1+(y-1)/4 := by
      unfold shift₁
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have h₂ : 2*y+shift₂ (x/4+1+(y-1)/4) = 4-2*x := by
      unfold shift₂
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have h₃ : x/4+1+(y-1)/4+shift₃ (4-2*x) = 1+(y-1)/4 := by
      unfold shift₃
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have h₄ : 4-2*x+shift₄ μ (1+(y-1)/4) = μ+(-2)*x-(y-1)^2 := by
      unfold shift₄
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    simp only [smooth_apply,h₁,h₂,h₃,h₄]

variable {n : ℕ∞}

private theorem h_smooth {p : ℝ × Plane → Plane} (hp : ContDiff ℝ n p)
    (s : ℝ → ℝ) (hs : ContDiff ℝ n s) :
    ContDiff ℝ n (fun w => horizontal s (p w)) :=
  hp.fst.add (hs.comp hp.snd) |>.prodMk hp.snd

private theorem v_smooth {p : ℝ × Plane → Plane} (hp : ContDiff ℝ n p)
    (s : ℝ → ℝ) (hs : ContDiff ℝ n s) :
    ContDiff ℝ n (fun w => vertical s (p w)) :=
  hp.fst.prodMk (hp.snd.add (hs.comp hp.fst))

private theorem hi_smooth {p : ℝ × Plane → Plane} (hp : ContDiff ℝ n p)
    (s : ℝ → ℝ) (hs : ContDiff ℝ n s) :
    ContDiff ℝ n (fun w => (horizontal s).symm (p w)) :=
  (hp.fst.sub (hs.comp hp.snd)).prodMk hp.snd

private theorem vi_smooth {p : ℝ × Plane → Plane} (hp : ContDiff ℝ n p)
    (s : ℝ → ℝ) (hs : ContDiff ℝ n s) :
    ContDiff ℝ n (fun w => (vertical s).symm (p w)) :=
  hp.fst.prodMk (hp.snd.sub (hs.comp hp.fst))

private theorem profiles :
    ContDiff ℝ n shift₁ ∧ ContDiff ℝ n shift₂ ∧ ContDiff ℝ n shift₃ ∧
    ContDiff ℝ n (fun p : ℝ × ℝ => shift₄ p.1 p.2) := by
  unfold shift₁ shift₂ shift₃ shift₄
  simp only [div_eq_mul_inv,pow_two]
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- Smoothness in the parameter and the physical coordinates. -/
theorem smooth_family : ContDiff ℝ n (fun w : ℝ × Plane => smoothFamily w.1 w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => saddle w.2) := by
    change ContDiff ℝ n (fun w : ℝ × Plane => (w.2.1/4,2*w.2.2))
    simp only [div_eq_mul_inv]
    fun_prop
  have h := h_smooth (v_smooth (h_smooth h₀ _ h₁) _ h₂) _ h₃
  exact h.fst.prodMk (h.snd.add (h₄.comp (contDiff_fst.prodMk h.fst)))

/-- The inverse is also jointly smooth. -/
theorem smooth_family_inverse :
    ContDiff ℝ n (fun w : ℝ × Plane => (smoothFamily w.1).symm w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => (vertical (shift₄ w.1)).symm w.2) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.sub (h₄.comp (contDiff_fst.prodMk contDiff_snd.fst)))
  have h := hi_smooth (vi_smooth (hi_smooth h₀ _ h₃) _ h₂) _ h₁
  have hs : ContDiff ℝ n saddle.symm := by
    change ContDiff ℝ n (fun p : Plane => (4*p.1,p.2/2))
    simp only [div_eq_mul_inv]
    fun_prop
  exact hs.comp h

/-- The explicit diffeomorphism at zero has a nonzero homoclinic point. -/
theorem smooth_homoclinic :
    smoothFamily 0 0 = 0 ∧ ((1,0) : Plane) ≠ 0 ∧
    Tendsto (fun j : ℕ => (⇑(smoothFamily 0))^[j] (1,0)) atTop (𝓝 0) ∧
    HasBackwardOrbit (smoothFamily 0) (1,0) :=
  homoclinic (smooth_model 0) (by norm_num) (by norm_num)

/-- Every sufficiently large least period occurs in an open parameter
window in any given neighborhood of the contact. -/
theorem smooth_birth (V : Set ℝ) (hV : V ∈ 𝓝 (0:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ V ∧
      ∀ μ ∈ Ioo a b, k+1 ∈ sinkPeriods box (smoothFamily μ) :=
  birth_windows (fun μ => smoothFamily μ) (1/4) 2 (-2) (by norm_num) (by norm_num)
    (Eventually.of_forall smooth_model) V hV

end QuadraticBirth

