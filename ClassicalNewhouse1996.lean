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
# The real-multiplier dissipative case of Gonchenko–Shilnikov–Turaev (1996)

Proof scripts for the quadratic return-map calculation, quantitative local
sink birth, localization, least-period counting and the Baire argument.
The dense-tangency theorem (Theorem 1, citing Ref. 27), actual nonlinear
renormalization and persistence in the specified family remain explicit
mathematical dependencies. This is NOT an unconditional proof of Theorem 8.
Source: https://www.ma.imperial.ac.uk/~dturaev/mypapers/chaos1996.pdf
Pages 16, 18–21, 24–25, and Section IV.
-/

noncomputable section
open Set Metric Filter Topology Function
namespace ClassicalNewhouse1996

/-! ### A. Exact algebra in a quadratic transition model (cf. Lemma 1).
The saddle's local linear map has already been iterated: s = lambda^k,
t = gamma^(-k). This is a special polynomial transition, not the general
smooth return map in the paper. The sign of s or t is immaterial. -/

def rawReturn (a b c X rho s t mu : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X + a*s*p.1 + b*(p.2/t-rho), mu + c*s*p.1 - (p.2/t-rho)^2)

def affineScale (b X rho t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (X+4*b*t*z.1, t*(rho+t*z.2))

def affineUnscale (b X rho t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1-X)/(4*b*t), (p.2/t-rho)/t)

def parameterCenter (c X rho s t M : ℝ) : ℝ := t*rho-c*s*X+t^2*M

theorem affine_inverse (b X rho t : ℝ) (hb : b ≠ 0) (ht : t ≠ 0)
    (z : ℝ × ℝ) : affineUnscale b X rho t (affineScale b X rho t z) = z := by
  apply Prod.ext
  · change (X+4*b*t*z.1-X)/(4*b*t) = z.1
    field_simp [hb, ht]; ring
  · change (t*(rho+t*z.2)/t-rho)/t = z.2
    field_simp [ht]; ring

/-- Exact weighted form of a single-round quadratic return. The terms
    proportional to s/t are small precisely under sectional dissipation. -/
theorem exact_quadratic_rescaling (a b c X rho s t M : ℝ)
    (hb : b ≠ 0) (ht : t ≠ 0) (z : ℝ × ℝ) :
    affineUnscale b X rho t
      (rawReturn a b c X rho s t (parameterCenter c X rho s t M)
        (affineScale b X rho t z)) =
      (z.2/4 + a*s*z.1 + a*s*X/(4*b*t), M-z.2^2+4*c*b*(s/t)*z.1) := by
  apply Prod.ext
  · simp only [affineUnscale, rawReturn, affineScale, parameterCenter]
    field_simp [hb, ht]; ring
  · simp only [affineUnscale, rawReturn, affineScale, parameterCenter]
    field_simp [ht]; ring

/-- The key error factor is (lambda*gamma)^k, not lambda^k alone. -/
theorem ratio_of_powers (l g : ℝ) (_hg : g ≠ 0) (k : ℕ) :
    l^k / (g^k)⁻¹ = (l*g)^k := by
  rw [div_inv_eq_mul, mul_pow]

theorem sectional_error_decay (l g : ℝ) (h : |l*g| < 1) :
    Tendsto (fun k : ℕ => (l*g)^k) atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one h

/-! ### B. Quantitative local sink birth from the parabola limit.
The first stable output of (x,y) -> (y,M-y^2) is rescaled by 1/4.
E may contain the additional strongly stable coordinates. On a ball of
radius 1/8 this weighted model is 1/4-Lipschitz. An error bounded by
1/32 in value and 1/4 in Lipschitz constant leaves a strict contraction.
This uses genuine multidimensional contraction, not just stability of
one coordinate. -/

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev radius : ℝ := 1/8

def parabola (v : E) (M : ℝ) (z : E × ℝ) : E × ℝ :=
  (z.2 • v, M-z.2^2)

omit [NormedSpace ℝ E] in
private theorem snd_bound (z : E × ℝ) : |z.2| ≤ ‖z‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_right _ _

omit [NormedSpace ℝ E] in
private theorem mem_ball_norm {z : E × ℝ} :
    z ∈ closedBall (0 : E × ℝ) radius ↔ ‖z‖ ≤ radius := by
  simp [Metric.mem_closedBall, dist_eq_norm]

theorem parabola_value_bound (v : E) (M : ℝ)
    (hv : ‖v‖ ≤ 1/4) (hM : |M| ≤ 1/64)
    {z : E × ℝ} (hz : ‖z‖ ≤ radius) : ‖parabola v M z‖ ≤ 1/32 := by
  have hy : |z.2| ≤ (1:ℝ)/8 := (snd_bound z).trans hz
  have hy2 : |z.2| * |z.2| ≤ (1:ℝ)/64 := by
    calc
      |z.2| * |z.2| ≤ (1/8:ℝ)*(1/8) :=
        mul_le_mul hy hy (abs_nonneg _) (by norm_num)
      _ = 1/64 := by norm_num
  rw [parabola, Prod.norm_def]
  apply max_le
  · change ‖z.2 • v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |z.2| * ‖v‖ ≤ (1/8:ℝ)*(1/4) := mul_le_mul hy hv (norm_nonneg _) (by norm_num)
      _ = 1/32 := by norm_num
  · change ‖M-z.2^2‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      |M-z.2^2| ≤ |M|+|z.2^2| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le M 0 (z.2^2)
      _ ≤ 1/32 := by rw [pow_two, abs_mul]; linarith

/-- Concrete Lipschitz inequality for the weighted parabolic model. -/
theorem parabola_difference_bound (v : E) (M : ℝ)
    (hv : ‖v‖ ≤ 1/4) {z w : E × ℝ}
    (hz : ‖z‖ ≤ radius) (hw : ‖w‖ ≤ radius) :
    ‖parabola v M z-parabola v M w‖ ≤ (1/4:ℝ)*‖z-w‖ := by
  have hy : |z.2| ≤ (1:ℝ)/8 := (snd_bound z).trans hz
  have hw' : |w.2| ≤ (1:ℝ)/8 := (snd_bound w).trans hw
  have hd : |z.2-w.2| ≤ ‖z-w‖ := snd_bound (z-w)
  have hs : |z.2+w.2| ≤ (1:ℝ)/4 := by
    calc
      |z.2+w.2| ≤ |z.2|+|w.2| := abs_add_le _ _
      _ ≤ 1/4 := by linarith
  rw [Prod.norm_def]
  apply max_le
  · change ‖z.2 • v-w.2 • v‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      |z.2-w.2| * ‖v‖ ≤ ‖z-w‖*(1/4:ℝ) :=
        mul_le_mul hd hv (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · change ‖(M-z.2^2)-(M-w.2^2)‖ ≤ _
    rw [Real.norm_eq_abs]
    have he : (M-z.2^2)-(M-w.2^2) = (w.2-z.2)*(z.2+w.2) := by ring
    rw [he, abs_mul, abs_sub_comm w.2 z.2]
    calc
      |z.2-w.2| * |z.2+w.2| ≤ ‖z-w‖*(1/4:ℝ) :=
        mul_le_mul hd hs (abs_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _

/-- From quantitative error estimates, obtain a true fixed point with a
strictly contracting derivative. Only differentiability is requested;
the derivative bound is deduced rather than supplied. -/
theorem perturbed_parabola_sink [CompleteSpace E]
    (v : E) (M : ℝ) (R : E × ℝ → E × ℝ)
    (hv : ‖v‖ ≤ 1/4) (hM : |M| ≤ 1/64)
    (herr : ∀ z, ‖z‖ ≤ radius → ‖R z-parabola v M z‖ ≤ 1/32)
    (hlip : ∀ z w, ‖z‖ ≤ radius → ‖w‖ ≤ radius →
      ‖(R z-parabola v M z)-(R w-parabola v M w)‖ ≤ (1/4:ℝ)*‖z-w‖)
    (hdiff : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ R z) :
    ∃ z : E × ℝ, ‖z‖ ≤ 1/16 ∧ R z = z ∧
      ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), HasFDerivAt R L z ∧ ‖L‖ ≤ 1/2 := by
  let C := closedBall (0 : E × ℝ) radius
  have hval : ∀ z : E × ℝ, z ∈ C → ‖R z‖ ≤ 1/16 := by
    intro z hz
    have hn := mem_ball_norm.mp hz
    calc
      ‖R z‖ = ‖parabola v M z+(R z-parabola v M z)‖ := by
        congr 1; abel
      _ ≤ ‖parabola v M z‖+‖R z-parabola v M z‖ := norm_add_le _ _
      _ ≤ 1/16 := by linarith [parabola_value_bound v M hv hM hn, herr z hn]
  have hmap : MapsTo R C C := by
    intro z hz
    apply mem_ball_norm.mpr
    have hh := hval z hz
    dsimp [radius]
    linarith
  have hdist : ∀ z ∈ C, ∀ w ∈ C, dist (R z) (R w) ≤ (1/2:ℝ)*dist z w := by
    intro z hz w hw
    rw [dist_eq_norm, dist_eq_norm]
    have hn := mem_ball_norm.mp hz
    have hm := mem_ball_norm.mp hw
    calc
      ‖R z-R w‖ = ‖(parabola v M z-parabola v M w)+
          ((R z-parabola v M z)-(R w-parabola v M w))‖ := by
        congr 1; abel
      _ ≤ ‖parabola v M z-parabola v M w‖+
          ‖(R z-parabola v M z)-(R w-parabola v M w)‖ := norm_add_le _ _
      _ ≤ (1/2:ℝ)*‖z-w‖ := by
        linarith [parabola_difference_bound v M hv hn hm, hlip z w hn hm]
  let K : NNReal := 1/2
  have hK : K < 1 := by norm_num [K]
  have hLip : LipschitzOnWith K R C := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa [K] using hdist z hz w hw
  have hrestrict : ContractingWith K (Set.MapsTo.restrict R C C hmap) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (R z.val) (R w.val) ≤ (K:ℝ)*dist z.val w.val
    simpa [K] using hdist z.val z.property w.val w.property
  have hcomplete : IsComplete C := isClosed_closedBall.isComplete
  have hzero : (0 : E × ℝ) ∈ C := by norm_num [C, radius]
  obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint' hcomplete hmap hrestrict hzero (by simp)
  have heq : R z = z := hfix
  have hsmall : ‖z‖ ≤ 1/16 := by simpa only [heq] using hval z hz
  have hlt : ‖z‖ < radius := by dsimp [radius]; linarith
  have hnhds : C ∈ 𝓝 z := by
    have hb : z ∈ ball (0 : E × ℝ) radius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hlt
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall
  let L := fderiv ℝ R z
  have hL : HasFDerivAt R L z := (hdiff z hlt).hasFDerivAt
  have hnorm := hL.le_of_lipschitzOn hnhds hLip
  refine ⟨z,hsmall,heq,L,hL,?_⟩
  simpa [K] using hnorm

end Local

/-! ### C. Localized sinks and orbit counting.
The derivative criterion is imposed in an invertible linear chart with
translation. This is coordinate invariant in the usual spectral sense
(strict norm bound implies spectral radius < 1), but the spectral theorem
itself is not formalized here. Whole orbits, not periodic points, are counted. -/
section Dynamics
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def orbitSet (f : X → X) (x : X) : Set X := range (fun n : ℕ => (f^[n]) x)

def chartReturn (f : X → X) (n : ℕ) (e : X ≃L[ℝ] X) (o : X) (z : X) : X :=
  e ((f^[n]) (o+e.symm z)-o)

def LocalSink (U : Set X) (f : X → X) (x : X) : Prop :=
  orbitSet f x ⊆ U ∧ ∃ (n : ℕ) (e : X ≃L[ℝ] X) (o z : X) (L : X →L[ℝ] X),
    0 < n ∧ x = o+e.symm z ∧ Function.IsPeriodicPt f n x ∧
    HasFDerivAt (chartReturn f n e o) L z ∧ ‖L‖ < 1

def sinkPeriods (U : Set X) (f : X → X) : Set ℕ :=
  {m | ∃ x, LocalSink U f x ∧ Function.minimalPeriod f x = m}

def sinkOrbits (U : Set X) (f : X → X) : Set (Set X) :=
  {O | ∃ x, LocalSink U f x ∧ O = orbitSet f x}

theorem localSink_periodic {U : Set X} {f : X → X} {x : X}
    (h : LocalSink U f x) : x ∈ Function.periodicPts f := by
  obtain ⟨_,n,e,o,z,L,hn,_,hp,_,_⟩ := h
  exact Function.minimalPeriod_pos_iff_mem_periodicPts.mp (Function.IsPeriodicPt.minimalPeriod_pos hn hp)

theorem chart_fixed_is_periodic (f : X → X) (n : ℕ) (e : X ≃L[ℝ] X) (o z : X)
    (h : chartReturn f n e o z = z) : Function.IsPeriodicPt f n (o+e.symm z) := by
  have h' : (f^[n]) (o+e.symm z)-o = e.symm z := by
    apply e.injective
    simpa [chartReturn] using h
  change (f^[n]) (o+e.symm z) = o+e.symm z
  exact (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem least_period_from_first_return (f : X → X) (x : X) (n : ℕ)
    (hn : 0 < n) (hp : Function.IsPeriodicPt f n x)
    (C : Set X) (hx : x ∈ C)
    (hfirst : ∀ j, 0 < j → j < n → (f^[j]) x ∉ C) :
    Function.minimalPeriod f x = n := by
  have hpos := Function.IsPeriodicPt.minimalPeriod_pos hn hp
  have hle := Function.IsPeriodicPt.minimalPeriod_le hn hp
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  apply hfirst _ hpos hlt
  have hr : (f^[Function.minimalPeriod f x]) x = x := Function.isPeriodicPt_minimalPeriod f x
  rw [hr]
  exact hx

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Distinct least periods force distinct orbit sets. -/
theorem period_constant_on_orbit {f : X → X} {x y : X}
    (hy : y ∈ Function.periodicPts f) (hx : x ∈ orbitSet f y) :
    Function.minimalPeriod f x = Function.minimalPeriod f y := by
  obtain ⟨k,rfl⟩ := hx
  exact Function.minimalPeriod_apply_iterate hy k

noncomputable def periodLabel (f : X → X) (O : Set X) : ℕ := by
  classical
  exact if h : O.Nonempty then Function.minimalPeriod f (Classical.choose h) else 0

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem periodLabel_orbit {f : X → X} {x : X} (hx : x ∈ Function.periodicPts f) :
    periodLabel f (orbitSet f x) = Function.minimalPeriod f x := by
  have hne : (orbitSet f x).Nonempty := ⟨x,0,rfl⟩
  rw [periodLabel, dif_pos hne]
  exact period_constant_on_orbit hx (Classical.choose_spec hne)

theorem infinite_orbits_of_unbounded_periods (U : Set X) (f : X → X)
    (h : ∀ N : ℕ, ∃ m ∈ sinkPeriods U f, N < m) : (sinkOrbits U f).Infinite := by
  classical
  intro hf
  have hfin := hf.image (periodLabel f)
  obtain ⟨N,hN⟩ := hfin.bddAbove
  obtain ⟨m,hm,hlarge⟩ := h N
  obtain ⟨x,hx,hperiod⟩ := hm
  have hmem : m ∈ periodLabel f '' sinkOrbits U f := by
    refine ⟨orbitSet f x, ⟨x,hx,rfl⟩, ?_⟩
    exact (periodLabel_orbit (localSink_periodic hx)).trans hperiod
  exact (not_lt_of_ge (hN hmem)) hlarge

end Dynamics

/-! ### C2. Bridge from a rescaled strip to an actual localized sink.
The orbit and first-return checks prevent sinks of an auxiliary extension
or repeated returns to the same short cycle from being counted. -/
section Strip
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem localized_sink_from_strip
    (f : E × ℝ → E × ℝ) (U C : Set (E × ℝ)) (n : ℕ)
    (e : (E × ℝ) ≃L[ℝ] (E × ℝ)) (o : E × ℝ) (v : E) (M : ℝ)
    (hn : 0 < n) (hv : ‖v‖ ≤ 1/4) (hM : |M| ≤ 1/64)
    (herr : ∀ z, ‖z‖ ≤ radius → ‖chartReturn f n e o z-parabola v M z‖ ≤ 1/32)
    (hlip : ∀ z w, ‖z‖ ≤ radius → ‖w‖ ≤ radius →
      ‖(chartReturn f n e o z-parabola v M z)-
        (chartReturn f n e o w-parabola v M w)‖ ≤ (1/4:ℝ)*‖z-w‖)
    (hdiff : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ (chartReturn f n e o) z)
    (hlocal : ∀ z, ‖z‖ ≤ radius → chartReturn f n e o z = z →
      orbitSet f (o+e.symm z) ⊆ U)
    (hfirst : ∀ z, ‖z‖ ≤ radius → chartReturn f n e o z = z →
      (o+e.symm z) ∈ C ∧ ∀ j, 0 < j → j < n → (f^[j]) (o+e.symm z) ∉ C) :
    n ∈ sinkPeriods U f := by
  obtain ⟨z,hz,hfix,L,hL,hnorm⟩ := perturbed_parabola_sink v M
    (chartReturn f n e o) hv hM herr hlip hdiff
  have hz' : ‖z‖ ≤ radius := by dsimp [radius]; linarith
  have hp := chart_fixed_is_periodic f n e o z hfix
  obtain ⟨hc,hfirst'⟩ := hfirst z hz' hfix
  refine ⟨o+e.symm z, ?_, least_period_from_first_return f _ n hn hp C hc hfirst'⟩
  exact ⟨hlocal z hz' hfix, n,e,o,z,L,hn,rfl,hp,hL,lt_of_le_of_lt hnorm (by norm_num)⟩

/-- Data which must come from a genuine localized first-return strip,
not from an abstract parabola or a map outside the parameter family. -/
structure StripCertificate (f : E × ℝ → E × ℝ) (U : Set (E × ℝ)) (n : ℕ) where
  sectionSet : Set (E × ℝ)
  chart : (E × ℝ) ≃L[ℝ] (E × ℝ)
  origin : E × ℝ
  stableOutput : E
  parameter : ℝ
  period_pos : 0 < n
  stable_bound : ‖stableOutput‖ ≤ 1/4
  parameter_bound : |parameter| ≤ 1/64
  value_error : ∀ z, ‖z‖ ≤ radius →
    ‖chartReturn f n chart origin z-parabola stableOutput parameter z‖ ≤ 1/32
  lip_error : ∀ z w, ‖z‖ ≤ radius → ‖w‖ ≤ radius →
    ‖(chartReturn f n chart origin z-parabola stableOutput parameter z)-
      (chartReturn f n chart origin w-parabola stableOutput parameter w)‖ ≤ (1/4:ℝ)*‖z-w‖
  differentiable : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ (chartReturn f n chart origin) z
  localized : ∀ z, ‖z‖ ≤ radius → chartReturn f n chart origin z = z →
    orbitSet f (origin+chart.symm z) ⊆ U
  first_return : ∀ z, ‖z‖ ≤ radius → chartReturn f n chart origin z = z →
    (origin+chart.symm z) ∈ sectionSet ∧
    ∀ j, 0 < j → j < n → (f^[j]) (origin+chart.symm z) ∉ sectionSet

theorem StripCertificate.certifies_period {f : E × ℝ → E × ℝ}
    {U : Set (E × ℝ)} {n : ℕ} (C : StripCertificate f U n) :
    n ∈ sinkPeriods U f :=
  localized_sink_from_strip f U C.sectionSet n C.chart C.origin C.stableOutput C.parameter
    C.period_pos C.stable_bound C.parameter_bound C.value_error C.lip_error
    C.differentiable C.localized C.first_return

end Strip

/-! ### D. Theorem 8's accumulation/refinement step in Baire form.
T is the set of good, dissipative, unfoldable quadratic tangencies in a
specified Newhouse interval (use its subtype as P). Density is the
substantive input from Theorem 1; birth is the local renormalization input.
Neither hypothesis says anything about coexistence of multiple sinks.
-/
section Parameter
variable {P : Type*} [TopologicalSpace P] [BaireSpace P]

def largePeriodRegion (S : P → Set ℕ) (N : ℕ) : Set P :=
  {p | ∃ m ∈ S p, N < m}

omit [BaireSpace P] in
theorem large_period_region_open (S : P → Set ℕ)
    (hpersist : ∀ m : ℕ, IsOpen {p | m ∈ S p}) (N : ℕ) :
    IsOpen (largePeriodRegion S N) := by
  have heq : largePeriodRegion S N = ⋃ m : {m : ℕ // N < m}, {p | m.val ∈ S p} := by
    ext p
    constructor
    · rintro ⟨m,hm,hN⟩
      exact mem_iUnion.mpr ⟨⟨m,hN⟩,hm⟩
    · intro hp
      obtain ⟨m,hm⟩ := mem_iUnion.mp hp
      exact ⟨m.val,hm,m.property⟩
  rw [heq]
  exact isOpen_iUnion (fun m => hpersist m.val)

omit [BaireSpace P] in
theorem large_period_region_dense (S : P → Set ℕ) (T : Set P)
    (hdense : Dense T)
    (hbirth : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ p ∈ V, ∃ m ∈ S p, N < m) (N : ℕ) :
    Dense (largePeriodRegion S N) := by
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨t,htV,htT⟩ := hdense.inter_open_nonempty V hV hne
  obtain ⟨p,hp,m,hm,hN⟩ := hbirth t htT V hV htV N
  exact ⟨p,hp,⟨m,hm,hN⟩⟩

/-- The residual set is an intersection of open dense sets. This is a
proof of the simultaneity step of Theorem 8, without assuming a refinement
oracle or that finite multistability already holds on dense sets. -/
theorem residual_unbounded_periods (S : P → Set ℕ) (T : Set P)
    (hdense : Dense T) (hpersist : ∀ m : ℕ, IsOpen {p | m ∈ S p})
    (hbirth : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ p ∈ V, ∃ m ∈ S p, N < m) :
    Dense {p | ∀ N : ℕ, ∃ m ∈ S p, N < m} := by
  have heq : {p | ∀ N : ℕ, ∃ m ∈ S p, N < m} = ⋂ N : ℕ, largePeriodRegion S N := by
    ext p
    simp [largePeriodRegion]
  rw [heq]
  exact dense_iInter_of_isOpen_nat (large_period_region_open S hpersist)
    (large_period_region_dense S T hdense hbirth)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restricted family version: all generated cycles are wholly in U.
P is an actual Newhouse interval subtype, not the ambient map space.
The geometric hypotheses are sufficient inputs, NOT proved here. -/
theorem theorem8_of_dense_tangencies_and_birth (F : P → X → X) (U : Set X) (T : Set P)
    (hdense : Dense T)
    (hpersist : ∀ m : ℕ, IsOpen {p | m ∈ sinkPeriods U (F p)})
    (hbirth : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ p ∈ V, ∃ m ∈ sinkPeriods U (F p), N < m) :
    Dense {p | (sinkOrbits U (F p)).Infinite} := by
  apply (residual_unbounded_periods (fun p => sinkPeriods U (F p)) T hdense hpersist hbirth).mono
  intro p hp
  exact infinite_orbits_of_unbounded_periods U (F p) hp

/-- An alternative requiring only open birth windows: no global
hyperbolic continuation theorem need be postulated. Every window is
verified for the actual family, and its least period is uniform. -/
theorem theorem8_of_dense_tangencies_and_windows (F : P → X → X) (U : Set X) (T : Set P)
    (hdense : Dense T)
    (hwindow : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ m : ℕ, N < m ∧ ∀ p ∈ W, m ∈ sinkPeriods U (F p)) :
    Dense {p | (sinkOrbits U (F p)).Infinite} := by
  let S : P → Set ℕ := fun p => {m | p ∈ interior {q | m ∈ sinkPeriods U (F q)}}
  have hopen : ∀ m : ℕ, IsOpen {p | m ∈ S p} := by
    intro m
    change IsOpen (interior {q | m ∈ sinkPeriods U (F q)})
    exact isOpen_interior
  have hbirth : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ p ∈ V, ∃ m ∈ S p, N < m := by
    intro t ht V hV htV N
    obtain ⟨W,hW,⟨p,hp⟩,hsub,m,hm,hgood⟩ := hwindow t ht V hV htV N
    refine ⟨p,hsub hp,m,?_,hm⟩
    change p ∈ interior {q | m ∈ sinkPeriods U (F q)}
    exact (interior_maximal hgood hW) hp
  apply (residual_unbounded_periods S T hdense hopen hbirth).mono
  intro p hp
  apply infinite_orbits_of_unbounded_periods U (F p)
  intro N
  obtain ⟨m,hm,hlarge⟩ := hp N
  have hmem : p ∈ interior {q | m ∈ sinkPeriods U (F q)} := hm
  exact ⟨m,show p ∈ {q | m ∈ sinkPeriods U (F q)} from interior_subset hmem,hlarge⟩

/-- Main concrete reduction of the (1,1) case of Theorem 8.
Assume dense good tangencies and arbitrarily long, uniformly certified
strips on nonempty open subwindows of the very same parameter space.
The resulting dense set consists of parameters with infinitely many
localized, strictly derivative-contracting periodic orbits. -/
theorem theorem8_of_certified_strip_windows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : P → (E × ℝ) → (E × ℝ)) (U : Set (E × ℝ)) (T : Set P)
    (hdense : Dense T)
    (hstrips : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ n : ℕ, N < n ∧ ∀ p ∈ W, Nonempty (StripCertificate (F p) U n)) :
    Dense {p | (sinkOrbits U (F p)).Infinite} := by
  apply theorem8_of_dense_tangencies_and_windows F U T hdense
  intro t ht V hV htV N
  obtain ⟨W,hopen,hne,hsub,n,hn,hcert⟩ := hstrips t ht V hV htV N
  refine ⟨W,hopen,hne,hsub,n,hn,?_⟩
  intro p hp
  obtain ⟨C⟩ := hcert p hp
  exact C.certifies_period

end Parameter

end ClassicalNewhouse1996



