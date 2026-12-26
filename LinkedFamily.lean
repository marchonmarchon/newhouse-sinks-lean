import HorseshoePlaques

/-!
# A smooth dissipative horseshoe with a quadratic return in the gaps

The horizontal contractions have ratio 1/3, the inverse vertical contractions
have ratio 2/5. Their thicknesses therefore have product at least two.
A third horizontal strip in the middle gap is bent into the vertical gap.
Global shear formulas ensure invertibility, also outside the square.
-/

noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts

def fifths : SystemData where
  f b x := (if b then 3/5 else 0) + (2/5)*x
  df _ _ := 2/5
  ρ := 2/5
  L := 0
  ρ_pos := by norm_num
  ρ_lt := by norm_num
  L_nonneg := le_rfl
  maps := by
    intro b x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    cases b <;> simp [BoundedDistortion.I] <;> constructor <;> linarith
  deriv := by
    intro b x hx
    simpa using (((hasDerivAt_id' x).const_mul (2/5 : ℝ)).const_add (if b then (3/5:ℝ) else 0))
  pos := by intros; norm_num
  upper := by intros; exact le_rfl
  log_lip := by intros; simp
  left_zero := by norm_num
  right_one := by norm_num
  gap := by norm_num

theorem fifths_thick : NewhouseGap.Thick fifths.presentation.frame 2 := by
  have hD : fifths.toBranches.D = 1 := by
    change Real.exp ((0 : ℝ) / (1-2/5)) = 1
    simp
  apply fifths.dynamical_thickness_ranked 2 (by norm_num)
  · rw [hD]
    change (2:ℝ) * (1 * ((3/5 + 2/5*0) - (0 + 2/5*1))) ≤ 0 + 2/5*1
    norm_num
  · rw [hD]
    change (2:ℝ) * (1 * ((3/5 + 2/5*0) - (0 + 2/5*1))) ≤ 1 - (3/5 + 2/5*0)
    norm_num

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


private def shift₁ (y : ℝ) := 3*Real.smoothTransition (10*(y-1)) +
  (2/3-3)*Real.smoothTransition (10*(y-7/5))
private def shift₂ (x : ℝ) := (-3/2)*Real.smoothTransition (3*x-1) +
  Real.smoothTransition (x-1)*(3/2+4-5/4+3*(x-3))
private def shift₃ (y : ℝ) := Real.smoothTransition (y-1)*(1/2-3-(y-4)/3)
private def shift₄ (d x : ℝ) := Real.smoothTransition (12*(x-1/3)) *
  Real.smoothTransition (12*(2/3-x)) * (3*(x-1/2)+(x-1/2)^2-4-d)

def family (μ : ℝ) : Plane ≃ Plane :=
  (((saddle.trans (horizontal shift₁)).trans (vertical shift₂)).trans
    (horizontal shift₃)).trans (vertical (shift₄ μ))

private theorem smooth_apply (μ x y : ℝ) :
    family μ (x,y) =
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
theorem smooth_family : ContDiff ℝ n (fun w : ℝ × Plane => family w.1 w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => saddle w.2) := by
    change ContDiff ℝ n (fun w : ℝ × Plane => (w.2.1/3,5*w.2.2/2))
    simp only [div_eq_mul_inv]
    fun_prop
  have h := h_smooth (v_smooth (h_smooth h₀ _ h₁) _ h₂) _ h₃
  exact h.fst.prodMk (h.snd.add (h₄.comp (contDiff_fst.prodMk h.fst)))

/-- The inverse is also jointly smooth. -/
theorem smooth_family_inverse :
    ContDiff ℝ n (fun w : ℝ × Plane => (family w.1).symm w.2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profiles (n := n)
  have h₀ : ContDiff ℝ n (fun w : ℝ × Plane => (vertical (shift₄ w.1)).symm w.2) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.sub (h₄.comp (contDiff_fst.prodMk contDiff_snd.fst)))
  have h := hi_smooth (vi_smooth (hi_smooth h₀ _ h₃) _ h₂) _ h₁
  have hs : ContDiff ℝ n saddle.symm := by
    change ContDiff ℝ n (fun p : Plane => (3*p.1,2*p.2/5))
    simp only [div_eq_mul_inv]
    fun_prop
  exact hs.comp h

theorem bottom (d x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 2/5) :
    family d (x,y) = (x/3,5*y/2) := by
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

theorem top (d x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
    family d (x,3/5+2/5*y) = (2/3+1/3*x,y) := by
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
    rw [Real.smoothTransition.zero_of_nonpos (x := 12*(2/3-(2/3+1/3*x))) (by linarith)]
    ring
  simp only [smooth_apply,h₁,h₂,h₃,h₄]

theorem strips (d : ℝ) : Plaques (family d) Prod.mk thirds fifths where
  isom x y z := by simp [Prod.dist_eq]
  origin := rfl
  strip b x y hx hy := by
    cases b
    · change family d (x,0+2/5*y) = (0+1/3*x,y)
      rw [bottom d x _ hx.2 (by linarith [hy.2])]
      apply Prod.ext <;> dsimp <;> ring
    · exact top d x y hx hy

/-- The gate is an image of an actual vertical arc by the very same map. -/
theorem gate (d x u : ℝ) (hx : x ∈ I) (hu : |u| ≤ 1/20) :
    family d (x,1/2+6*u/5) = (1/2-u,x-d+u^2) := by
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

theorem derivative (d : ℝ) : HasFDerivAt (⇑(family d)) (QuadraticBirth.diagonal (1/3) (5/2)) 0 := by
  apply (QuadraticBirth.diagonal (1/3) (5/2)).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) (by norm_num : (0:ℝ) < 2/5)] with p hp
  have hn : ‖p‖ < 2/5 := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hx := (le_abs_self p.1).trans ((norm_fst_le p).trans hn.le)
  have hy := (le_abs_self p.2).trans ((norm_snd_le p).trans hn.le)
  change family d (p.1,p.2) = ((1/3)*p.1,(5/2)*p.2)
  rw [bottom d _ _ (by linarith) hy]
  apply Prod.ext <;> dsimp <;> ring

end LinkedHorseshoe
