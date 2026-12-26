import TentThickness
import HolonomyThickness

/-! GTS 1993 Lemmas 5--7, final order of choices. In particular, the
holonomy loss must be bounded independently of the tent truncation N.
The first positive projected thickness and this uniform loss are
mathematical obligations on the actual connecting geometry. -/
open Set NewhouseGap
namespace RussianThicknessChoice

theorem nat_le_tent_thickness (N : ℕ) : (N:ℝ) ≤ TentSurvivor.tau N := by
  unfold TentSurvivor.tau
  induction N with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h : (0:ℝ) ≤ n := by positivity
    linarith

/-- Choose N after the first horseshoe and a uniform holonomy loss have
been fixed. The extra factor 1/2 is a perturbation margin. -/
theorem choose_N (s c : ℝ) (hs : 0<s) (hc : 0<c) :
    ∃ N : ℕ, 1≤N ∧ 1<s*c*(TentSurvivor.tau N/2) := by
  have hsc : 0<s*c := mul_pos hs hc
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (2/(s*c)))
  have h1 : (1:ℝ)<N := lt_of_le_of_lt (le_max_left _ _) hN
  have h2 : 2/(s*c)<(N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hN1 : 1≤N := by exact_mod_cast h1.le
  have h3 := (div_lt_iff₀ hsc).mp h2
  have h4 := mul_le_mul_of_nonneg_left (nat_le_tent_thickness N) hsc.le
  refine ⟨N,hN1,?_⟩
  nlinarith only [h3,h4]

/-- Thickness is monotone in the requested lower bound. -/
theorem thick_weaken (K : Frame) (s t : ℝ) (h : s≤t) (ht : Thick K t) : Thick K s := by
  constructor
  · intro g
    have he := mul_le_mul_of_nonneg_right h g.width_pos.le
    exact ⟨he.trans (ht.1 g).1,he.trans (ht.1 g).2⟩
  · intro g j hj
    have he := mul_le_mul_of_nonneg_right h g.width_pos.le
    exact ⟨fun ho => he.trans ((ht.2 g j hj).1 ho),
      fun ho => he.trans ((ht.2 g j hj).2 ho)⟩

/-- Perturbation budget: for T≥1, eta≤1/8 and D≤3/2, the bound from
NearCriticalThickness is at least half the exact tent thickness. -/
theorem perturbation_half (T η D : ℝ) (hT : 1≤T) (hη : 0≤η)
    (hη8 : η≤1/8) (hD : 0<D) (hD2 : D≤3/2) :
    T/2≤((T-η)/(1+η))/D := by
  have hden : 0<1+η := by linarith
  have hh : (1+η)*D≤27/16 := by
    have h := mul_le_mul (show 1+η≤9/8 by linarith) hD2 hD.le (by norm_num : (0:ℝ)≤9/8)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0≤T/2 by linarith)
  have h₂ : T/2*((1+η)*D)≤T-η := by nlinarith only [h₁,hT,hη8]
  apply (le_div_iff₀ hD).2
  apply (le_div_iff₀ hden).2
  nlinarith only [h₂]

/-- Once the actual quotient has half the reference thickness and an
ordered chart with uniform lower secant ratio c, the contact curve has
thickness at least c*T/2. The first horseshoe is already projected. -/
theorem projected_contact (K J : Frame) (C : HolonomyThickness.OrderedChart J)
    (s c T : ℝ) (hs : 0<s) (hc : 0<c) (hT : 0<T)
    (hK : Thick K s) (hJ : Thick J (T/2)) (hchart : c≤C.m/C.M)
    (hprod : 1<s*c*(T/2))
    (h₁ : K.lo<C.f J.lo) (h₂ : C.f J.lo<K.hi) (h₃ : K.hi<C.f J.hi) :
    ∃ y ∈ K.carrier, y ∈ C.imageFrame.carrier := by
  have ht : Thick C.imageFrame (c*(T/2)) :=
    thick_weaken _ _ _ (mul_le_mul_of_nonneg_right hchart (by linarith))
      (C.image_thick (T/2) (by linarith) hJ)
  have hp : 1<s*(c*(T/2)) := by simpa only [mul_assoc] using hprod
  exact gap_lemma_interleaved K C.imageFrame s (c*(T/2)) hs (by positivity) hp hK ht h₁ h₂ h₃

end RussianThicknessChoice
