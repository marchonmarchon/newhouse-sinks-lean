import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Nonlinear single-round return estimates for a real rank-one saddle

A quantitative variant of the rescaling in Gonchenko–Shilnikov–Turaev
(1996), Lemma 1 and the multidimensional discussion in Section IV.
The saddle is assumed exactly linear on its local chart. The transition
need not be polynomial. Taylor/mean-value bounds are explicit hypotheses.
This module does not prove Theorem 1.
-/

noncomputable section
open Set Metric Filter Topology
namespace NonlinearReturn1996

section Estimates
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev r : ℝ := 1/8

def sx (A : E →L[ℝ] E) (Q : E) (t : ℝ) (z : E × ℝ) : E :=
  A (Q + t • z.1)

def uy (t : ℝ) (z : E × ℝ) : ℝ := t*z.2

omit [NormedSpace ℝ E] in
private theorem fst_le (z : E × ℝ) : ‖z.1‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

omit [NormedSpace ℝ E] in
private theorem snd_le (z : E × ℝ) : |z.2| ≤ ‖z‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_right _ _

theorem sx_bound (A : E →L[ℝ] E) (Q : E) (t B : ℝ) (z : E × ℝ)
    (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B) (ht : |t| ≤ 1) (hz : ‖z‖ ≤ r) :
    ‖sx A Q t z‖ ≤ 2*B*‖A‖ := by
  have hz1 : ‖z.1‖ ≤ 1 := (fst_le z).trans (hz.trans (by norm_num [r]))
  have hs : ‖t • z.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖z.1‖ ≤ 1*1 := mul_le_mul ht hz1 (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hq : ‖Q+t • z.1‖ ≤ 2*B := by
    linarith [norm_add_le Q (t • z.1)]
  calc
    ‖sx A Q t z‖ ≤ ‖A‖ * ‖Q+t • z.1‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (2*B) := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = _ := by ring

theorem sx_difference (A : E →L[ℝ] E) (Q : E) (t : ℝ) (z w : E × ℝ) :
    ‖sx A Q t z - sx A Q t w‖ ≤ ‖A‖*|t| * ‖z-w‖ := by
  have he : sx A Q t z - sx A Q t w = A (t • (z.1-w.1)) := by
    simp only [sx, ← map_sub, smul_sub]
    congr 1; abel
  rw [he]
  calc
    ‖A (t • (z.1-w.1))‖ ≤ ‖A‖ * ‖t • (z.1-w.1)‖ := A.le_opNorm _
    _ = ‖A‖ * (|t| * ‖z.1-w.1‖) := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖A‖ * (|t| * ‖z-w‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (fst_le (z-w)) (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

omit [NormedSpace ℝ E] in
theorem uy_bound (t : ℝ) (z : E × ℝ) (hz : ‖z‖ ≤ r) :
    |uy t z| ≤ |t| * r := by
  rw [uy, abs_mul]
  exact mul_le_mul_of_nonneg_left ((snd_le z).trans hz) (abs_nonneg _)

omit [NormedSpace ℝ E] in
theorem uy_difference (t : ℝ) (z w : E × ℝ) :
    |uy t z - uy t w| ≤ |t| * ‖z-w‖ := by
  have he : uy t z - uy t w = t*(z.2-w.2) := by unfold uy; ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_left (snd_le (z-w)) (abs_nonneg _)

/-- Two unscaled bounds: Lipschitz in the stable input, and a mixed bound
in the unstable input proportional to the stable input size. The latter
is essential: a generic uniform Lipschitz bound would not survive t^-2. -/
def CouplingBounds (C : E → ℝ → W) (B R h : ℝ) : Prop :=
  (∀ x x' u, ‖x‖ ≤ R → ‖x'‖ ≤ R → |u| ≤ h*r →
    ‖C x u-C x' u‖ ≤ B*‖x-x'‖) ∧
  (∀ x u u', ‖x‖ ≤ R → |u| ≤ h*r → |u'| ≤ h*r →
    ‖C x u-C x u'‖ ≤ B*‖x‖*|u-u'|)

omit [NormedSpace ℝ W] in
/-- Raw mixed-term estimate. Both weak and strong stable directions are
included in E, so no projection onto a scalar stable variable is needed. -/
theorem coupling_decay (A : E →L[ℝ] E) (Q : E) (t B : ℝ)
    (C : E → ℝ → W) (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B) (ht : |t| ≤ 1)
    (hA : 128*B^2*‖A‖ ≤ |t|)
    (hc : CouplingBounds C B (2*B*‖A‖) |t|)
    (z w : E × ℝ) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w)‖ ≤
      (3/128:ℝ)*|t|^2*‖z-w‖ := by
  have hx := sx_bound A Q t B z hB hQ ht hz
  have hx' := sx_bound A Q t B w hB hQ ht hw
  have hu := uy_bound t z hz
  have hu' := uy_bound t w hw
  have h1 := hc.1 (sx A Q t z) (sx A Q t w) (uy t z) hx hx' hu
  have h2 := hc.2 (sx A Q t w) (uy t z) (uy t w) hx' hu hu'
  have hb0 : 0 ≤ B := by linarith
  have hb2 : B ≤ B^2 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hB)]
  have hcoeff : (B+2*B^2)*‖A‖ ≤ (3/128:ℝ)*|t| := by
    calc
      (B+2*B^2)*‖A‖ ≤ (3*B^2)*‖A‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith
      _ ≤ (3/128:ℝ)*|t| := by linarith [hA]
  calc
    ‖C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w)‖ ≤
        ‖C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t z)‖ +
        ‖C (sx A Q t w) (uy t z)-C (sx A Q t w) (uy t w)‖ := by
      have he : C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w) =
        (C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t z)) +
        (C (sx A Q t w) (uy t z)-C (sx A Q t w) (uy t w)) := by abel
      rw [he]
      exact norm_add_le _ _
    _ ≤ B*‖sx A Q t z-sx A Q t w‖ + B*‖sx A Q t w‖*|uy t z-uy t w| := add_le_add h1 h2
    _ ≤ B*(‖A‖*|t| * ‖z-w‖) + B*(2*B*‖A‖)*(|t| * ‖z-w‖) := by
      have hdx := sx_difference A Q t z w
      have hdu := uy_difference t z w
      gcongr
    _ = ((B+2*B^2)*‖A‖)*|t| * ‖z-w‖ := by ring
    _ ≤ ((3/128:ℝ)*|t|)*|t| * ‖z-w‖ := by gcongr
    _ = _ := by ring

/-- Signed scaling (negative multipliers are allowed). The scale d is t
for the stable component and t² for the unstable component. -/
def scaledError (A : E →L[ℝ] E) (Q : E) (t d : ℝ)
    (C : E → ℝ → W) (R : ℝ → W) (offset : W) (z : E × ℝ) : W :=
  d⁻¹ • (C (sx A Q t z) (uy t z) + R (uy t z) - offset)

/-- Nonlinear error is small in Lipschitz norm, not just pointwise.
All assumptions concern unscaled Taylor remainder functions. -/
theorem scaled_error_lipschitz (A : E →L[ℝ] E) (Q : E) (t d B : ℝ)
    (C : E → ℝ → W) (R : ℝ → W) (offset : W)
    (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B) (ht : |t| ≤ 1) (hd : d ≠ 0)
    (hden : |t|^2 ≤ |d|) (hA : 128*B^2*‖A‖ ≤ |t|)
    (hsmall : 128*B*|t| ≤ 1)
    (hc : CouplingBounds C B (2*B*‖A‖) |t|)
    (hr : ∀ u u', |u| ≤ |t| * r → |u'| ≤ |t| * r →
      ‖R u-R u'‖ ≤ B*|d| * |u-u'|)
    (z w : E × ℝ) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖scaledError A Q t d C R offset z-scaledError A Q t d C R offset w‖ ≤
      (1/32:ℝ)*‖z-w‖ := by
  have hb0 : 0 ≤ B := by linarith
  have hp : 0 < |d| := abs_pos.mpr hd
  have hC := coupling_decay A Q t B C hB hQ ht hA hc z w hz hw
  have hR := hr (uy t z) (uy t w) (uy_bound t z hz) (uy_bound t w hw)
  have hdu := uy_difference t z w
  have hsmall' : B*|t| ≤ (1/128:ℝ) := by linarith
  have hR' : ‖R (uy t z)-R (uy t w)‖ ≤ (1/128:ℝ)*|d| * ‖z-w‖ := by
    calc
      _ ≤ B*|d| * |uy t z-uy t w| := hR
      _ ≤ B*|d| * (|t| * ‖z-w‖) := by gcongr
      _ = (B*|t|)*|d| * ‖z-w‖ := by ring
      _ ≤ _ := by gcongr
  have hC' : ‖C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w)‖ ≤
      (3/128:ℝ)*|d| * ‖z-w‖ := hC.trans (by gcongr)
  have he : scaledError A Q t d C R offset z-scaledError A Q t d C R offset w =
      d⁻¹ • ((C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w)) +
      (R (uy t z)-R (uy t w))) := by
    simp only [scaledError, ← smul_sub]
    congr 1; abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |d|⁻¹ * (‖C (sx A Q t z) (uy t z)-C (sx A Q t w) (uy t w)‖ +
        ‖R (uy t z)-R (uy t w)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (abs_nonneg _))
    _ ≤ |d|⁻¹ * ((3/128:ℝ)*|d| * ‖z-w‖+(1/128:ℝ)*|d| * ‖z-w‖) := by gcongr
    _ = _ := by field_simp [ne_of_gt hp]; ring

/-- Stable value error at the strip center. Unlike the unstable error,
this need not vanish; sectional dissipation makes it small. -/
theorem stable_center_bound (A : E →L[ℝ] E) (Q : E) (t B : ℝ)
    (C : E → ℝ → W) (R : ℝ → W)
    (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B) (ht0 : t ≠ 0) (_ht : |t| ≤ 1)
    (hA : 128*B^2*‖A‖ ≤ |t|)
    (hc : CouplingBounds C B (2*B*‖A‖) |t|) (hC0 : C 0 0 = 0) (hR0 : R 0 = 0) :
    ‖scaledError A Q t t C R 0 (0 : E × ℝ)‖ ≤ (1/128:ℝ) := by
  have hb0 : 0 ≤ B := by linarith
  have hp : 0 < |t| := abs_pos.mpr ht0
  have hx : ‖A Q‖ ≤ ‖A‖*B := (A.le_opNorm Q).trans
    (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
  have hx' : ‖A Q‖ ≤ 2*B*‖A‖ := by
    calc
      _ ≤ ‖A‖*B := hx
      _ = B*‖A‖ := by ring
      _ ≤ _ := by gcongr; linarith
  have hzero : ‖(0:E)‖ ≤ 2*B*‖A‖ := by rw [norm_zero]; positivity
  have hu : |(0:ℝ)| ≤ |t| * r := by rw [abs_zero]; unfold r; positivity
  have h : ‖C (A Q) 0‖ ≤ B*‖A Q‖ := by
    simpa [hC0] using hc.1 (A Q) 0 0 hx' hzero hu
  have h' : ‖C (A Q) 0‖ ≤ |t|/128 := by
    calc
      _ ≤ B*‖A Q‖ := h
      _ ≤ B*(‖A‖*B) := by gcongr
      _ = B^2*‖A‖ := by ring
      _ ≤ _ := by linarith
  simp only [scaledError, sx, uy, Prod.fst_zero, Prod.snd_zero,
    smul_zero, add_zero, mul_zero, hR0, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |t|⁻¹ * (|t|/128) := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp [ne_of_gt hp]

omit [NormedSpace ℝ E] [NormedSpace ℝ W] in
/-- A center bound plus the derived Lipschitz bound gives uniform error.
The result is stronger than the previous 1/32 error tolerance. -/
theorem error_value_from_center (f : E × ℝ → W)
    (h0 : ‖f 0‖ ≤ (1/128:ℝ))
    (hL : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖f z-f w‖ ≤ (1/32:ℝ)*‖z-w‖)
    (z : E × ℝ) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ (3/256:ℝ) := by
  have hd := hL z 0 hz (by norm_num [r])
  rw [sub_zero] at hd
  calc
    ‖f z‖ = ‖(f z-f 0)+f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z-f 0‖+‖f 0‖ := norm_add_le _ _
    _ ≤ 3/256 := by dsimp [r] at hz; linarith

end Estimates

section Center
/-- Find the center in the actual one-parameter family. The correction
includes the stable-input offset and may depend on the parameter.
Uniform smallness on a fixed interval suffices; no constant-multiplier
assumption is made. -/
theorem center_parameter (e δ : ℝ) (c : ℝ → ℝ)
    (he : 0 ≤ e) (hδ : e < δ) (hc : ContinuousOn c (Icc (-δ) δ))
    (hb : ∀ a ∈ Icc (-δ) δ, |c a| ≤ e) :
    ∃ a ∈ Ioo (-δ) δ, a+c a=0 ∧ |a| ≤ e := by
  have hd : 0 < δ := lt_of_le_of_lt he hδ
  have hleft : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hright : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  let f : ℝ → ℝ := fun a => a+c a
  have hf : ContinuousOn f (Icc (-δ) δ) := continuous_id.continuousOn.add hc
  have hneg : f (-δ) < 0 := by
    have hh := (abs_le.mp (hb (-δ) hleft)).2
    dsimp [f]; linarith
  have hpos : 0 < f δ := by
    have hh := (abs_le.mp (hb δ hright)).1
    dsimp [f]; linarith
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc (show -δ ≤ δ by linarith) hf
    (show (0:ℝ) ∈ Icc (f (-δ)) (f δ) from ⟨hneg.le,hpos.le⟩)
  have ha' : a ∈ Ioo (-δ) δ := by
    constructor
    · by_contra h
      have hEq : a = -δ := le_antisymm (le_of_not_gt h) ha.1
      rw [hEq] at hz
      linarith
    · by_contra h
      have hEq : a = δ := le_antisymm ha.2 (le_of_not_gt h)
      rw [hEq] at hz
      linarith
  change a+c a=0 at hz
  refine ⟨a,ha',hz,?_⟩
  have hEq : a = -c a := by linarith
  rw [hEq, abs_neg]
  exact hb a ha
end Center

section Eventual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quantitative scale requirements follow from sectional dissipation,
not from a separate arbitrary rate assumption. A may have either sign
in its eigendirections; t may alternate in sign. -/
theorem sectional_eventual_scales (A : ℕ → E →L[ℝ] E) (t : ℕ → ℝ)
    (s g B : ℝ) (hs : 0 ≤ s) (hg : 1 < g) (hsg : s*g < 1)
    (hB : 1 ≤ B) (hA : ∀ n, ‖A n‖ ≤ s^n)
    (ht : ∀ n, |t n| = (g⁻¹)^n) :
    ∀ᶠ n : ℕ in atTop, t n ≠ 0 ∧ |t n| ≤ 1 ∧
      128*B^2*‖A n‖ ≤ |t n| ∧ 128*B*|t n| ≤ 1 := by
  have hg0 : 0 < g := by linarith
  have hi0 : 0 < g⁻¹ := inv_pos.mpr hg0
  have hi1 : g⁻¹ < 1 := by
    rw [← one_div]
    apply (div_lt_iff₀ hg0).2
    simpa using hg
  have hlim1 : Tendsto (fun n : ℕ => (128*B)* (g⁻¹)^n) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => 128*B) atTop (𝓝 (128*B)) := tendsto_const_nhds
    simpa using hc.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hi0.le hi1)
  have hlim2 : Tendsto (fun n : ℕ => (128*B^2)*(s*g)^n) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => 128*B^2) atTop (𝓝 (128*B^2)) := tendsto_const_nhds
    simpa using hc.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hs hg0.le) hsg)
  filter_upwards [(tendsto_order.1 hlim1).2 1 zero_lt_one,
    (tendsto_order.1 hlim2).2 1 zero_lt_one] with n hn1 hn2
  have htp : 0 < |t n| := by rw [ht]; exact pow_pos hi0 _
  have htne : t n ≠ 0 := abs_pos.mp htp
  have hscale : 128*B^2*s^n ≤ (g⁻¹)^n := by
    calc
      128*B^2*s^n = (128*B^2*(s*g)^n)*(g⁻¹)^n := by
        rw [mul_pow, inv_pow]
        field_simp [pow_ne_zero n (ne_of_gt hg0)]
      _ ≤ 1*(g⁻¹)^n := mul_le_mul_of_nonneg_right hn2.le (pow_nonneg hi0.le _)
      _ = _ := one_mul _
  refine ⟨htne, ?_, ?_, ?_⟩
  · rw [ht]
    exact pow_le_one₀ hi0.le hi1.le
  · rw [ht]
    exact (mul_le_mul_of_nonneg_left (hA n) (by positivity)).trans hscale
  · rw [ht]; exact hn1.le
end Eventual

section Windows
/-- An exact center, together with continuity of the rescaled parameter,
produces a nonempty open parameter window. The remaining return bounds
must hold uniformly on that window. -/
theorem small_parameter_window (V : Set ℝ) (a : ℝ) (M : ℝ → ℝ)
    (hV : IsOpen V) (ha : a ∈ V) (hM : Continuous M) (hzero : M a=0) :
    ∃ W : Set ℝ, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∀ p ∈ W, |M p| ≤ 1/64 := by
  let W := V ∩ M ⁻¹' Ioo (-(1/64:ℝ)) (1/64:ℝ)
  have hw : a ∈ W := by
    refine ⟨ha,?_⟩
    change M a ∈ Ioo _ _
    rw [hzero]; constructor <;> norm_num
  refine ⟨W,hV.inter (isOpen_Ioo.preimage hM),⟨a,hw⟩,inter_subset_left,?_⟩
  intro p hp
  have hm : M p ∈ Ioo (-(1/64:ℝ)) (1/64:ℝ) := hp.2
  exact abs_le.mpr ⟨hm.1.le,hm.2.le⟩
end Windows

end NonlinearReturn1996


