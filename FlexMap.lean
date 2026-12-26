import FlexBase
import LinkedAmbient

/-!
# A folded horseshoe with room for perturbations

The vertical transition layers are separated from both padded input
strips. The horizontal ones are separated from the padded output strips
and from the image of the quadratic gate. All three formulas therefore
hold on neighborhoods of the closed rectangles used for continuation.
-/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Newhouse QuadraticBirth
namespace LinkedHorseshoe.Flex

private def saddle : Plane ≃ Plane where
  toFun p := (p.1/3,5*p.2/2)
  invFun p := (3*p.1,2*p.2/5)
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


private def shift₁ (y : ℝ) := 3*Real.smoothTransition (20*(y-101/100)) +
  (2/3-3)*Real.smoothTransition (20*(y-141/100))
private def shift₂ (x : ℝ) := (-3/2)*Real.smoothTransition (4*(x-17/50)) +
  Real.smoothTransition (x-101/100)*(3/2+4-5/4+3*(x-3))
private def shift₃ (y : ℝ) := Real.smoothTransition (y-101/100)*(1/2-3-(y-4)/3)
private def shift₄ (d x : ℝ) := Real.smoothTransition (12*(x-17/50)) *
  Real.smoothTransition (12*(33/50-x)) * (3*(x-1/2)+(x-1/2)^2-4-d)

def paddedFamily (μ : ℝ) : Plane ≃ Plane :=
  (((saddle.trans (horizontal shift₁)).trans (vertical shift₂)).trans
    (horizontal shift₃)).trans (vertical (shift₄ μ))

private theorem smooth_apply (μ x y : ℝ) :
    paddedFamily μ (x,y) =
      let X := x/3+shift₁ (5*y/2)
      let Y := 5*y/2+shift₂ X
      let X' := X+shift₃ Y
      (X',Y+shift₄ μ X') := rfl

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
theorem padded_smooth : ContDiff ℝ n (fun w : ℝ × Plane => paddedFamily w.1 w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => saddle w.2) := by
    change ContDiff ℝ n (fun w : ℝ × Plane => (w.2.1/3,5*w.2.2/2))
    simp only [div_eq_mul_inv]
    fun_prop
  have h := h_smooth (v_smooth (h_smooth h₀ _ h₁) _ h₂) _ h₃
  exact h.fst.prodMk (h.snd.add (h₄.comp (contDiff_fst.prodMk h.fst)))

/-- The inverse is also jointly smooth. -/
theorem padded_smooth_inverse :
    ContDiff ℝ n (fun w : ℝ × Plane => (paddedFamily w.1).symm w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => (vertical (shift₄ w.1)).symm w.2) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.sub (h₄.comp (contDiff_fst.prodMk contDiff_snd.fst)))
  have h := hi_smooth (vi_smooth (hi_smooth h₀ _ h₃) _ h₂) _ h₁
  have hs : ContDiff ℝ n saddle.symm := by
    change ContDiff ℝ n (fun p : Plane => (3*p.1,2*p.2/5))
    simp only [div_eq_mul_inv]
    fun_prop
  exact hs.comp h

private def atParameter {r : ℕ} {G : ℝ → Plane ≃ Plane}
    (hf : ContDiff ℝ r (fun z : ℝ × Plane => G z.1 z.2))
    (hi : ContDiff ℝ r (fun z : ℝ × Plane => (G z.1).symm z.2))
    (d : ℝ) : CrDiffeo r Plane := by
  have hc : ContDiff ℝ r (fun z : Plane => (d,z)) := contDiff_const.prodMk contDiff_id
  have h : ContDiff ℝ r (⇑(G d)) := hf.comp hc
  have h' : ContDiff ℝ r (⇑(G d).symm) := hi.comp hc
  exact ⟨⟨G d,h.continuous,h'.continuous⟩,h,h'⟩

def paddedCurve (r : ℕ) : ℝ → CrDiffeo r Plane :=
  atParameter (G := paddedFamily) (contDiff_infty.mp padded_smooth r)
    (contDiff_infty.mp padded_smooth_inverse r)

theorem padded_continuous_curve (r : ℕ) : Continuous (paddedCurve r) :=
  curve_continuous (paddedCurve r) padded_smooth


def base (r : ℕ) : CrDiffeo r Plane := paddedCurve r (1/2)

theorem bottom (d x y : ℝ) (hx : x ≤ 1001/1000) (hy : y ≤ 403/1000) :
    paddedFamily d (x,y) = (x/3,5*y/2) := by
  have h₁ : x/3+shift₁ (5*y/2) = x/3 := by
    unfold shift₁
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₂ : 5*y/2+shift₂ (x/3) = 5*y/2 := by
    unfold shift₂
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₃ : x/3+shift₃ (5*y/2) = x/3 := by
    unfold shift₃
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₄ : 5*y/2+shift₄ d (x/3) = 5*y/2 := by
    unfold shift₄
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  simp only [smooth_apply,h₁,h₂,h₃,h₄]

theorem top (d x y : ℝ) (hx : x ∈ Icc (-(1/1000:ℝ)) (1001/1000))
    (hy : y ∈ Icc (-(3/400:ℝ)) (403/400)) :
    paddedFamily d (x,3/5+2/5*y) = (2/3+1/3*x,y) := by
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  have h₁ : x/3+shift₁ (5*(3/5+2/5*y)/2) = 2/3+1/3*x := by
    unfold shift₁
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have h₂ : 5*(3/5+2/5*y)/2+shift₂ (2/3+1/3*x) = y := by
    unfold shift₂
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₃ : 2/3+1/3*x+shift₃ y = 2/3+1/3*x := by
    unfold shift₃
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₄ : y+shift₄ d (2/3+1/3*x) = y := by
    unfold shift₄
    rw [Real.smoothTransition.zero_of_nonpos (x := 12*(33/50-(2/3+1/3*x))) (by linarith)]
    ring
  simp only [smooth_apply,h₁,h₂,h₃,h₄]

/-- The gate is an image of an actual vertical arc by the very same map. -/
theorem padded_gate (d x u : ℝ) (hx : x ∈ Icc (-(1/1000:ℝ)) (1001/1000)) (hu : |u| ≤ 51/1000) :
    paddedFamily d (x,1/2+6*u/5) = (1/2-u,x-d+u^2) := by
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hu₀,hu₁⟩ := abs_le.mp hu
  have h₁ : x/3+shift₁ (5*(1/2+6*u/5)/2) = x/3+3 := by
    unfold shift₁
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have h₂ : 5*(1/2+6*u/5)/2+shift₂ (x/3+3) = 4+3*u+x := by
    unfold shift₂
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have h₃ : x/3+3+shift₃ (4+3*u+x) = 1/2-u := by
    unfold shift₃
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have h₄ : 4+3*u+x+shift₄ d (1/2-u) = x-d+u^2 := by
    unfold shift₄
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  simp only [smooth_apply,h₁,h₂,h₃,h₄]


theorem gate (r : ℕ) (x u : ℝ) (hx : x ∈ P) (hu : |u| ≤ 1/20) :
    base r (x,1/2+6*u/5) = (1/2-u,x-1/2+u^2) := by
  obtain ⟨h₀,h₁⟩ := hx
  exact padded_gate (1/2) x u ⟨by linarith,by linarith⟩ (by linarith)

/-- The affine model on a physical horizontal strip. -/
def stripModel (b : Bool) (z : Plane) : Plane :=
  (side b + 1/3*z.1,5/2*(z.2-foot b))

private theorem strip_formula (r : ℕ) (b : Bool) (p : Plane)
    (hx : p.1 ∈ Icc (-(1/1000:ℝ)) (1001/1000))
    (hy : p.2 ∈ Icc (foot b-3/1000) (foot b+403/1000)) :
    base r p = stripModel b p := by
  obtain ⟨x,y⟩ := p
  change x ∈ Icc _ _ at hx
  change y ∈ Icc _ _ at hy
  change paddedFamily (1/2) (x,y) = _
  cases b
  · have hy' : y ≤ 403/1000 := by simpa [foot] using hy.2
    rw [bottom (1/2) x y hx.2 hy']
    simp only [stripModel,side,foot,Bool.false_eq_true,if_false]
    ext <;> dsimp <;> ring
  · let t := 5/2*(y-3/5)
    have h : y = 3/5+2/5*t := by unfold t; ring
    have ht : t ∈ Icc (-(3/400:ℝ)) (403/400) := by
      obtain ⟨h₀,h₁⟩ := hy
      norm_num [foot] at h₀ h₁
      unfold t
      constructor <;> linarith
    calc
      _ = paddedFamily (1/2) (x,3/5+2/5*t) := congrArg (fun z => paddedFamily (1/2) (x,z)) h
      _ = _ := top (1/2) x t hx ht

/-- The strip identity holds as a germ at the entire closed slab,
including its edges. -/
theorem slab_germ (r : ℕ) (b : Bool) {p : Plane} (hp : p ∈ slab b) :
    (⇑(base r)) =ᶠ[𝓝 p] stripModel b := by
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ := hp
  have hx : p.1 ∈ Ioo (-(1/1000:ℝ)) (1001/1000) := ⟨by linarith,by linarith⟩
  have hy : p.2 ∈ Ioo (foot b-3/1000) (foot b+403/1000) := ⟨by linarith,by linarith⟩
  have ha : ∀ᶠ z : Plane in 𝓝 p, z.1 ∈ Ioo (-(1/1000:ℝ)) (1001/1000) :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hb : ∀ᶠ z : Plane in 𝓝 p, z.2 ∈ Ioo (foot b-3/1000) (foot b+403/1000) :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hy)
  filter_upwards [ha,hb] with z h₁ h₂
  exact strip_formula r b z (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂)

/-- The fold formula also holds on a neighborhood of the closed gate. -/
theorem gate_germ (r : ℕ) {p : Plane} (hp : p ∈ gateBox) :
    (⇑(base r)) =ᶠ[𝓝 p] gateModel := by
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ := hp
  have hx : p.1 ∈ Ioo (-(1/1000:ℝ)) (1001/1000) := ⟨by linarith,by linarith⟩
  have hy : p.2 ∈ Ioo (44/100:ℝ) (56/100) := ⟨by linarith,by linarith⟩
  have ha : ∀ᶠ z : Plane in 𝓝 p, z.1 ∈ Ioo (-(1/1000:ℝ)) (1001/1000) :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hb : ∀ᶠ z : Plane in 𝓝 p, z.2 ∈ Ioo (44/100:ℝ) (56/100) :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hy)
  filter_upwards [ha,hb] with z h₁ h₂
  let u := 5/6*(z.2-1/2)
  have hu : |u| ≤ 51/1000 := by
    unfold u
    exact abs_le.mpr ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  have he : (z.1,1/2+6*u/5) = z := Prod.ext rfl (by dsimp [u]; ring)
  have h := padded_gate (1/2) z.1 u (Ioo_subset_Icc_self h₁) hu
  rw [he] at h
  exact h

end LinkedHorseshoe.Flex

