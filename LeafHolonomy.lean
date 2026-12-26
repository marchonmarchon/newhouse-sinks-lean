import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import HolonomyThickness

/-! Relative derivative control gives holonomy distortion across different
leaves, including transfer to the critical-height set. No differentiability
in the Cantor label is required. -/
noncomputable section
namespace LeafHolonomy
open Set NewhouseGap HolonomyThickness

/-- Integrate a relative derivative bound using the mean value theorem
for log d. The positivity premise is the noncrossing of the two leaves. -/
theorem log_separation (d dd : ℝ → ℝ) (l r L : ℝ)
    (hL : 0 ≤ L) (hp : ∀ x ∈ Icc l r, 0 < d x)
    (hd : ∀ x ∈ Icc l r, HasDerivAt d (dd x) x)
    (hb : ∀ x ∈ Icc l r, |dd x| ≤ L*d x)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |Real.log (d x)-Real.log (d y)| ≤ L*|x-y| := by
  have hlog (z : ℝ) (hz : z ∈ Icc l r) :
      HasDerivAt (fun z => Real.log (d z)) (dd z / d z) z :=
    (hd z hz).log (hp z hz).ne'
  have hb' (z : ℝ) (hz : z ∈ Icc l r) : |dd z / d z| ≤ L := by
    rw [abs_div,abs_of_pos (hp z hz)]
    exact (div_le_iff₀ (hp z hz)).mpr (hb z hz)
  have ordered (a b : ℝ) (ha : a ∈ Icc l r) (hc : b ∈ Icc l r)
      (hab : a < b) : |Real.log (d b)-Real.log (d a)| ≤ L*(b-a) := by
    have hi : Icc a b ⊆ Icc l r := fun z hz => ⟨ha.1.trans hz.1,hz.2.trans hc.2⟩
    have hcont : ContinuousOn (fun z => Real.log (d z)) (Icc a b) :=
      fun z hz => (hlog z (hi hz)).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun z => Real.log (d z))
      (fun z => dd z / d z) hab hcont (fun z hz => hlog z (hi ⟨hz.1.le,hz.2.le⟩))
    have he' := ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm
    rw [he',abs_mul,abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hb' c (hi ⟨hc'.1.le,hc'.2.le⟩)) (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm (Real.log (d x)) (Real.log (d y)),abs_sub_comm x y,
      abs_of_pos (sub_pos.mpr h)]
    exact ordered x y hx hy h
  · subst y; simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact ordered y x hy hx h

theorem exp_separation (d dd : ℝ → ℝ) (l r L : ℝ)
    (hL : 0 ≤ L) (hp : ∀ x ∈ Icc l r, 0 < d x)
    (hd : ∀ x ∈ Icc l r, HasDerivAt d (dd x) x)
    (hb : ∀ x ∈ Icc l r, |dd x| ≤ L*d x)
    {x x₀ : ℝ} (hx : x ∈ Icc l r) (h₀ : x₀ ∈ Icc l r) :
    Real.exp (-(L*(r-l)))*d x₀ ≤ d x ∧
      d x ≤ Real.exp (L*(r-l))*d x₀ := by
  have hdist : |x-x₀| ≤ r-l := abs_le.mpr ⟨by linarith [hx.1,h₀.2],by linarith [hx.2,h₀.1]⟩
  have hlog := (log_separation d dd l r L hL hp hd hb hx h₀).trans
    (mul_le_mul_of_nonneg_left hdist hL)
  have hlow : -(L*(r-l))+Real.log (d x₀) ≤ Real.log (d x) := by
    linarith [(abs_le.mp hlog).1]
  have hupp : Real.log (d x) ≤ L*(r-l)+Real.log (d x₀) := by
    linarith [(abs_le.mp hlog).2]
  constructor
  · have he := Real.exp_le_exp.mpr hlow
    simpa only [Real.exp_add,Real.exp_log (hp x₀ h₀),Real.exp_log (hp x hx)] using he
  · have he := Real.exp_le_exp.mpr hupp
    simpa only [Real.exp_add,Real.exp_log (hp x₀ h₀),Real.exp_log (hp x hx)] using he

/-- Pointwise pairwise separation bounds survive minimization over the
same interval. This permits different critical locations on each leaf. -/
theorem minimum_separation (h : ℝ → ℝ → ℝ) (c : ℝ → ℝ)
    (l r a b m M : ℝ) (ha : c a ∈ Icc l r) (hb : c b ∈ Icc l r)
    (hma : ∀ x ∈ Icc l r, h a (c a) ≤ h a x)
    (hmb : ∀ x ∈ Icc l r, h b (c b) ≤ h b x)
    (hs : ∀ x ∈ Icc l r, m*(b-a) ≤ h b x-h a x ∧ h b x-h a x ≤ M*(b-a)) :
    m*(b-a) ≤ h b (c b)-h a (c a) ∧
      h b (c b)-h a (c a) ≤ M*(b-a) := by
  exact ⟨by linarith [(hs (c b) hb).1,hma (c b) hb],
    by linarith [(hs (c a) ha).2,hmb (c a) ha]⟩

structure OrderedLeaves (K : Frame) where
  graph : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  l : ℝ
  r : ℝ
  base : ℝ
  base_mem : base ∈ Icc l r
  L : ℝ
  L_nonneg : 0 ≤ L
  normalization : ∀ a ∈ K.carrier, graph a base = a
  deriv : ∀ a ∈ K.carrier, ∀ x ∈ Icc l r, HasDerivAt (graph a) (slope a x) x
  separated : ∀ a ∈ K.carrier, ∀ b ∈ K.carrier, a < b →
    ∀ x ∈ Icc l r, 0 < graph b x-graph a x
  relative : ∀ a ∈ K.carrier, ∀ b ∈ K.carrier, a < b →
    ∀ x ∈ Icc l r, |slope b x-slope a x| ≤ L*(graph b x-graph a x)
  critical : ℝ → ℝ
  critical_mem : ∀ a ∈ K.carrier, critical a ∈ Icc l r
  minimizes : ∀ a ∈ K.carrier, ∀ x ∈ Icc l r, graph a (critical a) ≤ graph a x

namespace OrderedLeaves

variable {K : Frame} (F : OrderedLeaves K)

def height (a : ℝ) : ℝ := F.graph a (F.critical a)
def C : ℝ := F.L*(F.r-F.l)

theorem pair_bounds {a b : ℝ} (ha : a ∈ K.carrier) (hb : b ∈ K.carrier)
    (hab : a < b) {x : ℝ} (hx : x ∈ Icc F.l F.r) :
    Real.exp (-F.C)*(b-a) ≤ F.graph b x-F.graph a x ∧
      F.graph b x-F.graph a x ≤ Real.exp F.C*(b-a) := by
  have h := exp_separation (fun t => F.graph b t-F.graph a t)
    (fun t => F.slope b t-F.slope a t) F.l F.r F.L F.L_nonneg
    (F.separated a ha b hb hab)
    (fun t ht => (F.deriv b hb t ht).sub (F.deriv a ha t ht))
    (F.relative a ha b hb hab) hx F.base_mem
  simpa only [F.normalization a ha,F.normalization b hb,C] using h

theorem height_secant {a b : ℝ} (ha : a ∈ K.carrier) (hb : b ∈ K.carrier)
    (hab : a ≤ b) :
    Real.exp (-F.C)*(b-a) ≤ F.height b-F.height a ∧
      F.height b-F.height a ≤ Real.exp F.C*(b-a) := by
  rcases lt_or_eq_of_le hab with hh | hh
  · exact minimum_separation F.graph F.critical F.l F.r a b _ _
      (F.critical_mem a ha) (F.critical_mem b hb) (F.minimizes a ha) (F.minimizes b hb)
      (fun x hx => F.pair_bounds ha hb hh hx)
  · subst b; simp

/-- The upper secant bound gives continuity even when the labels form
only a Cantor set. -/
theorem height_continuous : ContinuousOn F.height K.carrier := by
  let M : NNReal := ⟨Real.exp F.C,(Real.exp_pos _).le⟩
  have hLip : LipschitzOnWith M F.height K.carrier := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    simp only [Real.dist_eq]
    change |F.height a-F.height b| ≤ Real.exp F.C*|a-b|
    rcases le_total a b with h | h
    · have hh := F.height_secant ha hb h
      have hpos := mul_nonneg (Real.exp_pos (-F.C)).le (sub_nonneg.mpr h)
      rw [abs_of_nonpos (by linarith [hh.1] : F.height a-F.height b ≤ 0),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hh.2,show Real.exp F.C * -(a-b) = Real.exp F.C*(b-a) by ring]
    · have hh := F.height_secant hb ha h
      have hpos := mul_nonneg (Real.exp_pos (-F.C)).le (sub_nonneg.mpr h)
      rw [abs_of_nonneg (by linarith [hh.1] : 0 ≤ F.height a-F.height b),abs_of_nonneg (sub_nonneg.mpr h)]
      exact hh.2
  exact hLip.continuousOn

noncomputable def heightChart : OrderedChart K where
  f := F.height
  continuous := F.height_continuous
  m := Real.exp (-F.C)
  M := Real.exp F.C
  m_pos := Real.exp_pos _
  M_pos := Real.exp_pos _
  secant := fun _ ha _ hb hab => F.height_secant ha hb hab

/-- Actual critical-height thickness, from leafwise relative derivative
bounds. The formula permits an arbitrarily nonconstant critical location. -/
theorem height_thick (τ : ℝ) (hτ : 0 ≤ τ) (ht : Thick K τ) :
    Thick F.heightChart.imageFrame ((Real.exp (-F.C)/Real.exp F.C)*τ) :=
  F.heightChart.image_thick τ hτ ht

end OrderedLeaves

export OrderedLeaves (height C pair_bounds height_secant height_continuous
  heightChart height_thick)

end LeafHolonomy

end
