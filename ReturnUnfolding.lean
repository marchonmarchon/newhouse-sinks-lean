import RussianTheorem
import SinkPersistence
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# From a family of raw return estimates to residual coexistence

The parameter center need not be known in closed form. A continuous
perturbation of a signed leaf height has a zero across a transverse
crossing when its endpoint corrections tend to zero. This selects the
parameters. A uniform small derivative estimate on a shrinking ball then
suffices. Only the local return identity is used. There is no hypothesis
that a sink exists or persists on an open window.
-/
noncomputable section
open Set Filter Topology Metric ClassicalNewhouse1996
open RussianRescaling2008 RussianNonlinearChart LeafTangencies

namespace Newhouse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The unscaled form at a candidate center. The perturbation has derivative
bounded by a times e on the full input ball. The formula is only required
on the chart ball. The strip includes the true itinerary and chart maps. -/
structure CenteredReturn (f : Phase E → Phase E) (U : Set (Phase E))
    (n : ℕ) (δ a : ℝ) where
  strip : NonlinearStrip f U n
  e : ℝ
  v : E
  R : Phase E → Phase E
  epos : 0 < e
  ele : e ≤ 1
  stable : δ * ‖v‖ ≤ 1/4
  origin : R 0 = 0
  smooth : ∀ x, ‖x‖ ≤ e/δ*radius → DifferentiableAt ℝ R x
  bound : ∀ x, ‖x‖ ≤ e/δ*radius → ‖fderiv ℝ R x‖ ≤ a*e
  formula : ∀ z, ‖z‖ < radius → strip.R z =
    inverseInputScale e δ (centeredCross e 0 v R (inputScale e δ z))
  diff : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ strip.R z
  domain : ∀ z, ‖z‖ < radius → z ∈ strip.region

variable {f : Phase E → Phase E} {U : Set (Phase E)} {n : ℕ} {δ a : ℝ}

/-- A derivative bound implies the secant estimate needed for rescaling. -/
theorem CenteredReturn.remainder (C : CenteredReturn f U n δ a) :
    RemainderBounds C.R C.e δ a 0 := by
  refine ⟨C.origin,?_⟩
  intro x y hx hy
  rw [zero_mul,add_zero]
  let B := closedBall (0 : Phase E) (C.e/δ*radius)
  have hb (w : Phase E) : w ∈ B ↔ ‖w‖ ≤ C.e/δ*radius := by
    simp only [B,mem_closedBall,dist_zero_right]
  exact (convex_closedBall (0 : Phase E) (C.e/δ*radius)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => C.smooth w ((hb w).mp hw)) (fun w hw => C.bound w ((hb w).mp hw))
    ((hb y).mpr hy) ((hb x).mpr hx)

/-- A local centered chart gives the prescribed least period, with no
assumed information about a fixed point of the rescaled return. -/
theorem CenteredReturn.sink (C : CenteredReturn f U n δ a) (hδ : 0 < δ)
    (hd : δ ≤ 1) (ha : 0 ≤ a) (hs : a ≤ δ/8) : n ∈ sinkPeriods U f := by
  let T := normalizedReturn C.e δ 0 C.v C.R
  have heq : ∀ z, ‖z‖ < radius → C.strip.R =ᶠ[𝓝 z] T := by
    intro z hz
    have hball : {w : Phase E | ‖w‖ < radius} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    filter_upwards [hball] with w hw
    exact (C.formula w hw).trans (exact_cross_scaling _ _ _ _ _ C.epos.ne' w)
  have hdif : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ T z :=
    fun z hz => (C.diff z hz).congr_of_eventuallyEq (heq z hz).symm
  obtain ⟨z,hz,hfix,L,hL,hnorm⟩ := sink_of_cross_remainder C.e δ 0 a 0 C.v C.R
    C.epos C.ele hδ hd ha le_rfl C.remainder
    (slow_scale_budget _ _ _ hδ hs (by positivity)) C.stable (by norm_num) hdif
  have hlt : ‖z‖ < radius := by unfold radius; linarith
  exact C.strip.certifies_period z (C.domain z hlt) ((heq z hlt).eq_of_nhds.trans hfix)
    L (hL.congr_of_eventuallyEq (heq z hlt)) (hnorm.trans_lt (by norm_num))

variable {P : Type*} [TopologicalSpace P] {F : P → Phase E → Phase E}

/-- Geometric input at a zero of a signed height. The return estimates
are only needed at roots of the corrected splitting equation. There is
no root-existence premise. The offset converges pointwise, and only
continuity on the local patch is required. -/
structure Unfolding (F : P → Phase E → Phase E) (U : Set (Phase E))
    (height : P → ℝ) (t : P) where
  patch : Set P
  open_patch : IsOpen patch
  base : t ∈ patch
  offset : ℕ → P → ℝ
  continuous : ∀ k, ContinuousOn (offset k) patch
  decay : ∀ p ∈ patch, Tendsto (fun k => offset k p) atTop (𝓝 0)
  period : ℕ → ℕ
  growth : Tendsto period atTop atTop
  δ : ℝ
  δpos : 0 < δ
  δle : δ ≤ 1
  a : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ a k
  small : Tendsto a atTop (𝓝 0)
  geometry : ∀ᶠ k in atTop, ∀ p ∈ patch, height p = offset k p →
    Nonempty (CenteredReturn (F p) U (period k) δ (a k))

/-- Height crossing finds the parameter. The first return, rescaling and
derivative estimates produce the sink at that parameter. -/
theorem Unfolding.birth {height : P → ℝ} {t : P} (D : Unfolding F U height t)
    (hc : Continuous height)
    (hcross : ∀ V : Set P, IsOpen V → t ∈ V →
      ∃ γ : ℝ → P, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧
        height (γ 0) < 0 ∧ 0 < height (γ 1))
    (V : Set P) (hV : IsOpen V) (ht : t ∈ V) (N : ℕ) :
    ∃ q ∈ V, ∃ m ∈ sinkPeriods U (F q), N < m := by
  obtain ⟨γ,hγ,hmap,hneg,hpos⟩ :=
    hcross (V ∩ D.patch) (hV.inter D.open_patch) ⟨ht,D.base⟩
  have hpath : MapsTo γ (Icc 0 1) D.patch := fun _ hw => (hmap hw).2
  have h0 := D.decay (γ 0) (hpath (left_mem_Icc.mpr (by norm_num)))
  have h1 := D.decay (γ 1) (hpath (right_mem_Icc.mpr (by norm_num)))
  have hev : ∀ᶠ k in atTop, height (γ 0) < D.offset k (γ 0) ∧
      D.offset k (γ 1) < height (γ 1) ∧ N < D.period k ∧ D.a k < D.δ/8 ∧
      ∀ p ∈ D.patch, height p = D.offset k p →
        Nonempty (CenteredReturn (F p) U (D.period k) D.δ (D.a k)) :=
    (h0.eventually (lt_mem_nhds hneg)).and
      ((h1.eventually (gt_mem_nhds hpos)).and ((D.growth.eventually (eventually_gt_atTop N)).and
        ((D.small.eventually (gt_mem_nhds (div_pos D.δpos (by norm_num)))).and D.geometry)))
  obtain ⟨k,hlo,hhi,hlarge,hsmall,hgeometry⟩ := hev.exists
  have hdiff : ContinuousOn (fun u => height (γ u) - D.offset k (γ u)) (Icc 0 1) :=
    (hc.comp_continuousOn hγ).sub ((D.continuous k).comp hγ hpath)
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hdiff
    (show (0:ℝ) ∈ Icc (height (γ 0) - D.offset k (γ 0))
      (height (γ 1) - D.offset k (γ 1)) from ⟨sub_nonpos.mpr hlo.le,sub_nonneg.mpr hhi.le⟩)
  obtain ⟨C⟩ := hgeometry (γ s) (hpath hs) (sub_eq_zero.mp hzero)
  exact ⟨γ s,(hmap hs).1,D.period k,C.sink D.δpos D.δle (D.nonneg k) hsmall.le,hlarge⟩

/-- One common parameter for infinitely many orbits, and robust finite
coexistence. The Gδ is identified by its unbounded least periods. -/
def Coexistence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (maps : P → X → X) (region : Set X) : Prop :=
  ∃ W : ℕ → Set P, (∀ N, IsOpen (W N)) ∧ (∀ N, Dense (W N)) ∧
    Dense (⋂ N, W N) ∧
    (∀ p ∈ ⋂ N, W N, (sinkOrbits region (maps p)).Infinite ∧
      ∀ N : ℕ, ∃ m ∈ sinkPeriods region (maps p), N < m) ∧
    (∀ n : ℕ, IsOpen {p | AtLeast n region (maps p)} ∧
      Dense {p | AtLeast n region (maps p)})

variable [BaireSpace P]

theorem coexistence_of_birth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {maps : P → X → X} {region : Set X}
    (hf : StateC1 maps) (ho : IsOpen region) (T : Set P) (hd : Dense T)
    (hbirth : ∀ t ∈ T, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ q ∈ V, ∃ m ∈ sinkPeriods region (maps q), N < m) :
    Coexistence maps region := by
  let S := fun p => sinkPeriods region (maps p)
  let W := largePeriodRegion S
  have hW : ∀ N, IsOpen (W N) := large_period_region_open S (hf.isOpen_sinkPeriod ho)
  have hD : ∀ N, Dense (W N) := large_period_region_dense S T hd hbirth
  have hI : Dense (⋂ N, W N) := dense_iInter_of_isOpen_nat hW hD
  have hlarge : ∀ p ∈ ⋂ N, W N, ∀ N : ℕ, ∃ m ∈ S p, N < m :=
    fun _ hp => mem_iInter.mp hp
  have hinf : ∀ p ∈ ⋂ N, W N, (sinkOrbits region (maps p)).Infinite :=
    fun p hp => infinite_orbits_of_unbounded_periods region (maps p) (hlarge p hp)
  refine ⟨W,hW,hD,hI,fun p hp => ⟨hinf p hp,hlarge p hp⟩,?_⟩
  intro n
  exact ⟨hf.isOpen_atLeast ho n,hI.mono fun _ hp => atLeast_of_infinite (hinf _ hp) n⟩

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Parameter version. The supplied charts have transverse height
crossings and a dense set of labels whose zero-height contacts admit
controlled returns. Every other step is a conclusion. -/
theorem coexistence_of_contact (hf : StateC1 F) (ho : IsOpen U)
    (L : LeafChart P A B) (G : Set (A × B)) (hG : Dense G)
    (hl : ∀ p, Continuous (L.difference p))
    (hc : ∀ l, Continuous (fun p => L.difference p l))
    (hcontact : ∀ p, ∃ l, L.difference p l = 0)
    (hcross : L.LocalCrossing)
    (hraw : ∀ t l, l ∈ G → L.difference t l = 0 →
      Nonempty (Unfolding F U (fun p => L.difference p l) t)) :
    Coexistence F U := by
  refine coexistence_of_birth hf ho (L.goodParameters G)
    (L.dense_good_parameters G hG hl hc hcontact hcross) ?_
  rintro t ⟨l,hg,hzero⟩
  obtain ⟨D⟩ := hraw t l hg hzero
  exact D.birth (hc l) (hcross t l hzero)

/-- From linked thick frames, transverse parameter derivatives and
centered local return data to a dense Gδ of infinitely many sinks. -/
theorem newhouse_of_frames (hf : StateC1 F) (ho : IsOpen U)
    (L : LeafChart P A B) (G : Set (A × B)) (hG : Dense G)
    (hl : ∀ p, Continuous (L.difference p))
    (hc : ∀ l, Continuous (fun p => L.difference p l))
    (hframes : ∀ p, Nonempty (L.ContactFrame p))
    (htrans : ∀ p l, L.difference p l = 0 →
      ∃ (α : ℝ → P) (d : ℝ), Continuous α ∧ α 0 = p ∧ d ≠ 0 ∧
        HasDerivAt (fun t => L.difference (α t) l) d 0)
    (hraw : ∀ t l, l ∈ G → L.difference t l = 0 →
      Nonempty (Unfolding F U (fun p => L.difference p l) t)) :
    Coexistence F U := by
  refine coexistence_of_contact hf ho L G hG hl hc ?_ (L.crossing_of_derivative htrans) hraw
  intro p
  obtain ⟨K⟩ := hframes p
  exact K.has_contact

/-- On a nonempty parameter domain, the residual conclusion has an
actual witness. The very same parameter lies in each finite window. -/
theorem Coexistence.witness [Nonempty P] (h : Coexistence F U) :
    ∃ p, (sinkOrbits U (F p)).Infinite ∧ ∀ n : ℕ, ∃ W : Set P,
      IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, AtLeast n U (F q) := by
  obtain ⟨_,_,_,hd,hgood,hopen⟩ := h
  obtain ⟨p,hp⟩ := hd.nonempty
  have hI := (hgood p hp).1
  exact ⟨p,hI,fun n => ⟨_,(hopen n).1,atLeast_of_infinite hI n,fun _ hq => hq⟩⟩

end Newhouse
