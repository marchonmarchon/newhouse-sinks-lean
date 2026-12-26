import MovingTangency
import LinkedFamily

/-!
# Simultaneous perturbations of the folded and transverse leaves

Both leaves may curve. We impose uniform error and label-secant estimates
only on the two Cantor sets. The contact follows without any control on
the derivatives in the graph variable beyond differentiability. Separate
curvature bounds give quadratic separation.
-/

noncomputable section
namespace LinkedHorseshoe.Parabola
open Set Function Filter Topology Newhouse DynamicalContacts

abbrev X := K thirds
abbrev Y := K fifths
abbrev T := Icc (-1:ℝ) 1
abbrev To := Ioo (-1:ℝ) 1

structure Small (C : Set ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  size : ∀ x ∈ C, ∀ t ∈ T, |E x t| ≤ 1/16
  secant : ∀ x ∈ C, ∀ z ∈ C, ∀ t ∈ T, |E z t-E x t| ≤ 1/16*|z-x|
  diff : ∀ x ∈ C, ∀ t ∈ T, DifferentiableAt ℝ (E x) t

def U (E : ℝ → ℝ → ℝ) (x t : ℝ) := x-1/2+t^2+E x t
def S (F : ℝ → ℝ → ℝ) (y t : ℝ) := y+F y t

variable {E F : ℝ → ℝ → ℝ} (hE : Small X E) (hF : Small Y F)

private theorem zero_T : (0:ℝ) ∈ T := by constructor <;> norm_num

private theorem bounds {x y t : ℝ} (hx : x ∈ X) (hy : y ∈ Y) (ht : t ∈ T)
    (e : Small X E) (f : Small Y F) :
    x-y-5/8+t^2 ≤ U E x t - S F y t ∧ U E x t - S F y t ≤ x-y-3/8+t^2 := by
  have h := abs_le.mp (e.size x hx t ht)
  have k := abs_le.mp (f.size y hy t ht)
  unfold U S
  constructor <;> linarith

def graphs : MovingGraphs thirds.presentation.frame fifths.presentation.frame (-1) 1 where
  U := U E
  S := S F
  a := 15/16
  A := 17/16
  b := 15/16
  B := 17/16
  ha := by norm_num
  hA := by norm_num
  hb := by norm_num
  hB := by norm_num
  order := by norm_num
  span := by norm_num
  du x hx t ht := (parabola_derivative (x-1/2) t).differentiableAt.add (hE.diff x hx t ht)
  ds y hy t ht := (differentiableAt_const y).add (hF.diff y hy t ht)
  usec := by
    intro x hx z hz h t ht
    have hsec := hE.secant x hx z hz t ht
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsec
    have he := abs_le.mp hsec
    unfold U
    constructor <;> linarith
  ssec := by
    intro y hy w hw h t ht
    have hsec := hF.secant y hy w hw t ht
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsec
    have he := abs_le.mp hsec
    unfold S
    constructor <;> linarith
  valley := by
    intro x hx y hy
    have hz := (bounds hx hy zero_T hE hF).2
    have hl := (bounds hx hy (show (-1:ℝ) ∈ T by constructor <;> norm_num) hE hF).1
    have hr := (bounds hx hy (show (1:ℝ) ∈ T by constructor <;> norm_num) hE hF).1
    exact ⟨0,zero_T,by linarith,by linarith⟩

include hE hF

theorem value_bounds {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) :
    x-y-5/8 ≤ (graphs hE hF).value x y ∧ (graphs hE hF).value x y ≤ x-y-3/8 := by
  obtain ⟨t,ht,he,hmin,_⟩ := (graphs hE hF).minimum hx hy
  change U E x t - S F y t = _ at he
  have hzero : (graphs hE hF).value x y ≤ U E x 0 - S F y 0 := hmin 0 zero_T
  constructor
  · linarith [(bounds hx hy (Ioo_subset_Icc_self ht) hE hF).1,sq_nonneg t]
  · linarith [(bounds hx hy zero_T hE hF).2]

/-- The effective thickness product is 2(15/17)² > 1. -/
theorem touch : (graphs hE hF).Touch := by
  apply (graphs hE hF).touch 1 2 (by norm_num) (by norm_num) thirds_thick fifths_thick
  · change (1:ℝ) ≤ ((17/16)⁻¹*(15/16)/((15/16)⁻¹*(17/16))*1)*2
    norm_num
  · exact (value_bounds hE hF (zero_K thirds) (zero_K fifths)).2.trans_lt (by norm_num)
  · have h : (1:ℝ) ∈ X := thirds.presentation.frame.hi_mem
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1-0-5/8)
      (value_bounds hE hF h (zero_K fifths)).1
  · have h : (1:ℝ) ∈ X := thirds.presentation.frame.hi_mem
    have k : (1:ℝ) ∈ Y := fifths.presentation.frame.hi_mem
    exact (value_bounds hE hF h k).2.trans_lt (by norm_num)

/-- A one-sided tangency persists for every permitted pair of errors.
The point of tangency is within one half of the original critical point. -/
theorem robust_contact :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ t ∈ To, |t| ≤ 1/2 ∧
      U E x t = S F y t ∧ deriv (U E x) t = deriv (S F y) t ∧
      ∀ z ∈ T, S F y z ≤ U E x z := by
  obtain ⟨x,hx,y,hy,t,ht,he,hd,h⟩ := touch hE hF
  change U E x t = S F y t at he
  have h₀ : S F y 0 ≤ U E x 0 := h 0 zero_T
  refine ⟨x,hx,y,hy,t,ht,?_,he,hd,h⟩
  have hl := (bounds hx hy (Ioo_subset_Icc_self ht) hE hF).1
  have hu := (bounds hx hy zero_T hE hF).2
  apply abs_le.mpr
  constructor <;> nlinarith

omit hE hF

/-- A scalar Hessian bound on each error in the graph coordinate. -/
structure SmallCurvature (C : Set ℝ) (e : ℝ → ℝ → ℝ) : Prop where
  second : ∀ x ∈ C, ∀ t ∈ To, DifferentiableAt ℝ (deriv (e x)) t
  bound : ∀ x ∈ C, ∀ t ∈ To, |deriv (deriv (e x)) t| ≤ 1/2

/-- One-dimensional strong convexity, proved by applying the mean value
theorem to the gap after subtraction of its tangent parabola. -/
theorem separation {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ To) (hz : f r = 0) (hc : deriv f r = 0)
    (hd : ∀ z ∈ T, DifferentiableAt ℝ f z)
    (hh : ∀ z ∈ To, DifferentiableAt ℝ (deriv f) z ∧ 1 ≤ deriv (deriv f) z) :
    ∀ z ∈ T, (z-r)^2/2 ≤ f z := by
  let g := fun z => f z - (z-r)^2/2
  let D := fun z => deriv f z - (z-r)
  have hD : ∀ z ∈ T, HasDerivAt g (D z) z := by
    intro z h
    have h₂ : HasDerivAt (fun t : ℝ => (t-r)^2/2) (z-r) z := by
      convert (((hasDerivAt_id' z).sub_const r).pow 2).div_const (2:ℝ) using 1
      ring
    exact (hd z h).hasDerivAt.sub h₂
  have hD' : ∀ z ∈ To, HasDerivAt D (deriv (deriv f) z - 1) z :=
    fun z h => (hh z h).1.hasDerivAt.sub ((hasDerivAt_id' z).sub_const r)
  have hmono : MonotoneOn D To := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun z h => (hD' z h).continuousAt.continuousWithinAt
    · exact fun z h => (hD' z (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro z h
      rw [(hD' z (interior_subset h)).deriv]
      exact sub_nonneg.mpr (hh z (interior_subset h)).2
  have hg : g r = 0 := by simp [g,hz]
  have he : D r = 0 := by simp [D,hc]
  have hm {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
      ∃ c ∈ Ioo a b, c ∈ To ∧ D c * (b-a) = g b-g a := by
    have hs : Icc a b ⊆ T := fun z h => ⟨ha.1.trans h.1,h.2.trans hb.2⟩
    obtain ⟨c,hc',hh'⟩ := exists_hasDerivAt_eq_slope g D hab
      (fun z h => (hD z (hs h)).continuousAt.continuousWithinAt)
      (fun z h => hD z (hs (Ioo_subset_Icc_self h)))
    exact ⟨c,hc',⟨ha.1.trans_lt hc'.1,hc'.2.trans_le hb.2⟩,
      (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hh'⟩
  intro z h
  apply sub_nonneg.mp
  change 0 ≤ g z
  rcases lt_trichotomy z r with hl|rfl|hl
  · obtain ⟨c,hm',h',heq⟩ := hm h (Ioo_subset_Icc_self hr) hl
    have ha := hmono h' hr hm'.2.le
    rw [he] at ha
    linarith [mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hl.le)]
  · exact hg.ge
  · obtain ⟨c,hm',h',heq⟩ := hm (Ioo_subset_Icc_self hr) h hl
    have ha := hmono hr h' hm'.1.le
    rw [he] at ha
    linarith [mul_nonneg ha (sub_nonneg.mpr hl.le)]

include hE hF

theorem curvature (cE : SmallCurvature X E) (cF : SmallCurvature Y F)
    {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) {t : ℝ} (ht : t ∈ To) :
    let g := fun z => U E x z - S F y z
    DifferentiableAt ℝ (deriv g) t ∧ 1 ≤ deriv (deriv g) t := by
  let g := fun z => U E x z - S F y z
  have hh : deriv g =ᶠ[𝓝 t] fun z => 2*z + deriv (E x) z - deriv (F y) z := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz
    exact (((parabola_derivative (x-1/2) z).add (hE.diff x hx z hz).hasDerivAt).sub
      ((hF.diff y hy z hz).hasDerivAt.const_add y)).deriv
  have hd : HasDerivAt (deriv g)
      (2 + deriv (deriv (E x)) t - deriv (deriv (F y)) t) t := by
    apply HasDerivAt.congr_of_eventuallyEq _ hh
    have hl : HasDerivAt (fun z : ℝ => 2*z) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2:ℝ)
    exact (hl.add (cE.second x hx t ht).hasDerivAt).sub (cF.second y hy t ht).hasDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  change 1 ≤ deriv (deriv g) t
  rw [hd.deriv]
  linarith [(abs_le.mp (cE.bound x hx t ht)).1,(abs_le.mp (cF.bound y hy t ht)).2]

/-- The critical point is a quadratic contact with a uniform separation
estimate on the entire interval, including its endpoints. -/
theorem quadratic_contact (cE : SmallCurvature X E) (cF : SmallCurvature Y F) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ t ∈ To, |t| ≤ 1/2 ∧
      U E x t = S F y t ∧ deriv (U E x) t = deriv (S F y) t ∧
      1 ≤ deriv (deriv fun z => U E x z - S F y z) t ∧
      ∀ z ∈ T, (z-t)^2/2 ≤ U E x z - S F y z := by
  obtain ⟨x,hx,y,hy,t,ht,habs,he,hd,_⟩ := robust_contact hE hF
  have hu : ∀ z ∈ T, DifferentiableAt ℝ (U E x) z := (graphs hE hF).du x hx
  have hs : ∀ z ∈ T, DifferentiableAt ℝ (S F y) z := (graphs hE hF).ds y hy
  have hc := fun z hz => curvature hE hF cE cF hx hy (t := z) hz
  refine ⟨x,hx,y,hy,t,ht,habs,he,hd,(hc t ht).2,?_⟩
  apply separation (f := fun z => U E x z - S F y z) ht (sub_eq_zero.mpr he) ?_
    (fun z hz => (hu z hz).sub (hs z hz)) hc
  exact ((hu t (Ioo_subset_Icc_self ht)).hasDerivAt.sub
    (hs t (Ioo_subset_Icc_self ht)).hasDerivAt).deriv.trans (sub_eq_zero.mpr hd)


omit hE hF in
private theorem nearby_end {A : DynamicalCantor.System} {x ε : ℝ} (hx : x ∈ K A) (hε : 0 < ε) :
    ∃ z ∈ ends A, z ∈ K A ∧ |z-x| < ε := by
  obtain ⟨z,hz,h⟩ := mem_closure_iff_nhds.mp (ends_dense hx) _ (Metric.ball_mem_nhds _ hε)
  refine ⟨z,h,?_,by simpa only [Metric.mem_ball,Real.dist_eq] using hz⟩
  obtain ⟨w,rfl⟩ := h
  exact word_mem (zero_K A) w

/-- An arbitrarily small vertical translation suffices to obtain a
contact between leaves with eventually-zero addresses on both sides. -/
theorem finite_contact {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ ends thirds, ∃ y ∈ ends fifths, ∃ s : ℝ, |s| < ε ∧ ∃ t ∈ To,
      U E x t = S F y t + s ∧ deriv (U E x) t = deriv (S F y) t ∧
      ∀ z ∈ T, S F y z + s ≤ U E x z := by
  obtain ⟨a,ha,b,hb,t,ht,_,he,_,hge⟩ := robust_contact hE hF
  obtain ⟨x,hx,hx',hxa⟩ := nearby_end ha (show 0 < ε/3 by linarith)
  obtain ⟨y,hy,hy',hyb⟩ := nearby_end hb (show 0 < ε/3 by linarith)
  obtain ⟨u,hu,hu',hmin,hder⟩ := (graphs hE hF).minimum hx' hy'
  let s := (graphs hE hF).value x y
  change U E x u - S F y u = s at hu'
  change ∀ z ∈ T, s ≤ U E x z - S F y z at hmin
  have hclose (z : ℝ) (hz : z ∈ T) :
      |(U E x z - S F y z) - (U E a z - S F b z)| < ε := by
    have h₁ := abs_le.mp (hE.secant a ha x hx' z hz)
    have h₂ := abs_le.mp (hF.secant b hb y hy' z hz)
    have h₃ := abs_lt.mp hxa
    have h₄ := abs_lt.mp hyb
    unfold U S
    apply abs_lt.mpr
    constructor <;> linarith
  refine ⟨x,hx,y,hy,s,?_,u,hu,?_,hder,fun z hz => ?_⟩
  · have h₁ := (abs_lt.mp (hclose t (Ioo_subset_Icc_self ht))).2
    have h₂ := (abs_lt.mp (hclose u (Ioo_subset_Icc_self hu))).1
    apply abs_lt.mpr
    constructor <;> linarith [hmin t (Ioo_subset_Icc_self ht),hge u (Ioo_subset_Icc_self hu)]
  · linarith
  · linarith [hmin z hz]

end LinkedHorseshoe.Parabola
