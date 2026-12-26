import ClassicalNewhouse1996

/-! GTS, Nonlinearity 21 (2008), §3.1, (3.5)--(3.8), in type (1,1)
with no nonleading unstable multipliers. The stable and unstable scales
are unequal. This module does not assume exact linearization. It starts
with the *centered, resolved* cross form and quantitative remainder
estimates; obtaining those estimates from arbitrary local dynamics is
still the normal-form/long-iterate obligation (Lemmas 6--8).

-/

noncomputable section
open Set Filter Topology ClassicalNewhouse1996
namespace RussianRescaling2008

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Phase (E : Type*) := E × ℝ

/-- Positive version of (3.7). The signs of gamma^k and D₀ are absorbed
into the centered coordinates and the coefficients. Their absolute values
must be included when establishing the input bounds. -/
def inputScale (e δ : ℝ) (z : Phase E) : Phase E :=
  ((e/δ) • z.1, e*z.2)

def outputScale (e δ : ℝ) (z : Phase E) : Phase E :=
  ((δ/e) • z.1, (e^2)⁻¹*z.2)

def error (e δ : ℝ) (R : Phase E → Phase E) (z : Phase E) : Phase E :=
  outputScale e δ (R (inputScale e δ z))

lemma input_sub (e δ : ℝ) (z w : Phase E) :
    inputScale e δ z-inputScale e δ w=inputScale e δ (z-w) := by
  apply Prod.ext
  · simp [inputScale, smul_sub]
  · simp [inputScale, mul_sub]

lemma output_sub (e δ : ℝ) (z w : Phase E) :
    outputScale e δ z-outputScale e δ w=outputScale e δ (z-w) := by
  apply Prod.ext
  · simp [outputScale, smul_sub]
  · simp [outputScale, mul_sub]

lemma input_norm (e δ : ℝ) (he : 0<e) (hδ : 0<δ) (hδ1 : δ≤1) (z : Phase E) :
    ‖inputScale e δ z‖ ≤ (e/δ)*‖z‖ := by
  have hscale : e ≤ e/δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hp : 0≤e/δ := (div_pos he hδ).le
  rw [Prod.norm_def]
  apply max_le
  · change ‖(e/δ) • z.1‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _) hp
  · change ‖e*z.2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos he]
    have hz : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    exact mul_le_mul hscale hz (norm_nonneg _) hp

lemma output_norm (e δ : ℝ) (he : 0<e) (he1 : e≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (z : Phase E) : ‖outputScale e δ z‖ ≤ (e^2)⁻¹*‖z‖ := by
  have he2 : 0<e^2 := sq_pos_of_pos he
  have hscale : δ/e ≤ (e^2)⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ he he2).2
    have h : δ*e ≤ 1 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr he1)]
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr h)]
  have hp : 0≤(e^2)⁻¹ := inv_nonneg.mpr he2.le
  rw [Prod.norm_def]
  apply max_le
  · change ‖(δ/e) • z.1‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ he)]
    exact mul_le_mul hscale (by rw [Prod.norm_def]; exact le_max_left _ _)
      (norm_nonneg _) hp
  · change ‖(e^2)⁻¹*z.2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_right _ _) hp

/-- The unscaled remainders have first derivatives of size a*e and
quadratic derivative bounds b*(‖x‖+‖y‖). This corresponds to the o(e) O₁
and o(1) O₂+ terms in (3.5), after the critical-point shifts. -/
def RemainderBounds (R : Phase E → Phase E) (e δ a b : ℝ) : Prop :=
  R 0 = 0 ∧ ∀ x y, ‖x‖≤e/δ*radius → ‖y‖≤e/δ*radius →
    ‖R x-R y‖ ≤ (a*e+b*(‖x‖+‖y‖))*‖x-y‖

/-- Main new bound: no exact linear local map is assumed. The anisotropic
amplification is at most a/δ + b/(4δ²) on the radius-1/8 ball. -/
theorem error_lip (e δ a b : ℝ) (R : Phase E → Phase E)
    (he : 0<e) (he1 : e≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (ha : 0≤a) (hb : 0≤b) (hR : RemainderBounds R e δ a b)
    (z w : Phase E) (hz : ‖z‖≤radius) (hw : ‖w‖≤radius) :
    ‖error e δ R z-error e δ R w‖ ≤
      (a/δ+b/(4*δ^2))*‖z-w‖ := by
  have hp := (div_pos he hδ).le
  have hq : 0≤(e^2)⁻¹ := inv_nonneg.mpr (sq_nonneg e)
  have hz' := (input_norm e δ he hδ hδ1 z).trans (mul_le_mul_of_nonneg_left hz hp)
  have hw' := (input_norm e δ he hδ hδ1 w).trans (mul_le_mul_of_nonneg_left hw hp)
  have hdiff : ‖inputScale e δ z-inputScale e δ w‖≤(e/δ)*‖z-w‖ := by
    rw [input_sub]; exact input_norm e δ he hδ hδ1 _
  have hcoef : a*e+b*(‖inputScale e δ z‖+‖inputScale e δ w‖) ≤
      a*e+b*(e/δ/4) := by
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hb
    dsimp [radius] at hz' hw'
    linarith
  have hcoefpos : 0≤a*e+b*(e/δ/4) := by positivity
  calc
    ‖error e δ R z-error e δ R w‖ =
        ‖outputScale e δ (R (inputScale e δ z)-R (inputScale e δ w))‖ := by
          simp only [error, output_sub]
    _ ≤ (e^2)⁻¹*‖R (inputScale e δ z)-R (inputScale e δ w)‖ :=
      output_norm e δ he he1 hδ hδ1 _
    _ ≤ (e^2)⁻¹*((a*e+b*(‖inputScale e δ z‖+‖inputScale e δ w‖))*
          ‖inputScale e δ z-inputScale e δ w‖) :=
      mul_le_mul_of_nonneg_left (hR.2 _ _ hz' hw') hq
    _ ≤ (e^2)⁻¹*((a*e+b*(e/δ/4))*((e/δ)*‖z-w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoef hdiff (norm_nonneg _) hcoefpos) hq
    _ = (a/δ+b/(4*δ^2))*‖z-w‖ := by field_simp [he.ne', hδ.ne']

lemma error_zero (e δ a b : ℝ) (R : Phase E → Phase E)
    (hR : RemainderBounds R e δ a b) : error e δ R 0=0 := by
  have h : inputScale e δ (0 : Phase E)=0 := by ext <;> simp [inputScale]
  rw [error, h, hR.1]
  ext <;> simp [outputScale]

/-- Equation (3.8) with a quantitative error, derived from (3.5).
The stable linear coefficient shrinks by δ, rather than requiring a
small original global-map coefficient. -/
def normalizedReturn (e δ M : ℝ) (v : E) (R : Phase E → Phase E) (z : Phase E) : Phase E :=
  parabola (δ • v) M z+error e δ R z

lemma normalized_error (e δ M : ℝ) (v : E) (R : Phase E → Phase E) (z : Phase E) :
    normalizedReturn e δ M v R z-parabola (δ • v) M z=error e δ R z := by
  unfold normalizedReturn
  abel

/-- The centered raw cross form after absorbing signed coefficients
into coordinates. Its unstable equation is e*ybar=e²*M-y²+R₂.
This identity verifies the rescaling rather than defining a new map
and asserting without proof that it is conjugate to the old one. -/
def centeredCross (e M : ℝ) (v : E) (R : Phase E → Phase E) (w : Phase E) : Phase E :=
  (w.2 • v+(R w).1, (e^2*M-w.2^2+(R w).2)/e)

def inverseInputScale (e δ : ℝ) (z : Phase E) : Phase E :=
  ((δ/e) • z.1,z.2/e)

theorem exact_cross_scaling (e δ M : ℝ) (v : E) (R : Phase E → Phase E)
    (he : e≠0) (z : Phase E) :
    inverseInputScale e δ (centeredCross e M v R (inputScale e δ z)) =
      normalizedReturn e δ M v R z := by
  apply Prod.ext
  · change (δ/e) • ((e*z.2) • v+(R (inputScale e δ z)).1) =
      z.2 • (δ • v)+(δ/e) • (R (inputScale e δ z)).1
    rw [smul_add, smul_smul, smul_smul]
    have h : (δ/e)*(e*z.2)=z.2*δ := by field_simp [he]
    rw [h]
  · change ((e^2*M-(e*z.2)^2+(R (inputScale e δ z)).2)/e)/e =
      M-z.2^2+(e^2)⁻¹*(R (inputScale e δ z)).2
    field_simp [he]

/-- Quantitative rescaling gives a hyperbolically contracting return.
One must still establish the return equals the actual long iterate,
and that its domain and orbit are localized. -/
theorem sink_of_cross_remainder [CompleteSpace E]
    (e δ M a b : ℝ) (v : E) (R : Phase E → Phase E)
    (he : 0<e) (he1 : e≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (ha : 0≤a) (hb : 0≤b) (hR : RemainderBounds R e δ a b)
    (hsmall : a/δ+b/(4*δ^2)≤1/4) (hv : δ*‖v‖≤1/4)
    (hM : |M|≤1/64)
    (hdiff : ∀ z, ‖z‖<radius → DifferentiableAt ℝ (normalizedReturn e δ M v R) z) :
    ∃ z : Phase E, ‖z‖≤1/16 ∧ normalizedReturn e δ M v R z=z ∧
      ∃ L : Phase E →L[ℝ] Phase E,
        HasFDerivAt (normalizedReturn e δ M v R) L z ∧ ‖L‖≤1/2 := by
  have hv' : ‖δ • v‖≤1/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]; exact hv
  have hlip : ∀ z w : Phase E, ‖z‖≤radius → ‖w‖≤radius →
      ‖error e δ R z-error e δ R w‖≤(1/4:ℝ)*‖z-w‖ := by
    intro z w hz hw
    exact (error_lip e δ a b R he he1 hδ hδ1 ha hb hR z w hz hw).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  apply perturbed_parabola_sink (δ • v) M _ hv' hM _ _ hdiff
  · intro z hz
    rw [normalized_error]
    have hh := hlip z 0 hz (by norm_num [radius])
    rw [error_zero e δ a b R hR, sub_zero, sub_zero] at hh
    dsimp [radius] at hz
    linarith
  · intro z w hz hw
    rw [normalized_error, normalized_error]
    exact hlip z w hz hw

/-- An explicit sufficient coefficient schedule for the slow δ limit.
It is useful for fixed finite bounds, without invoking unspecified o(1). -/
theorem slow_scale_budget (δ a b : ℝ) (hδ : 0<δ)
    (ha : a≤δ/8) (hb : b≤δ^2/2) : a/δ+b/(4*δ^2)≤1/4 := by
  have h1 : a/δ≤1/8 := (div_le_iff₀ hδ).2 (by linarith)
  have h2 : b/(4*δ^2)≤1/8 := (div_le_iff₀ (by positivity : 0<4*δ^2)).2 (by linarith)
  linarith

end RussianRescaling2008
