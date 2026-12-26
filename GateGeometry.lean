import MovingTangency
import LinkedLoops

/-!
# Persistence of a fold between two fixed Cantor families of lines

The input is an arbitrary Cʳ diffeomorphism in a neighborhood of the
explicit model, r ≥ 1. The output is an actual vertical input line which
is tangent after one iterate to a horizontal output line. The two lines
have Cantor labels. This statement concerns the geometry of the gate.
Dynamical identification of these lines uses additional strip identities.
-/

noncomputable section
namespace LinkedHorseshoe
open Newhouse QuadraticBirth Set Function Filter Topology BoundedDistortion DynamicalCantor
open DynamicalContacts

namespace Gate
abbrev W := Icc (11/25:ℝ) (14/25)
def u (v : ℝ) := 5/6*(v-1/2)
def height (F : Plane → Plane) (x v : ℝ) := (F (x,v)).2
def dx (F : Plane → Plane) (p : Plane) := (fderiv ℝ F p (1,0)).2

theorem deriv_x {F : Plane → Plane} (x v : ℝ) (h : DifferentiableAt ℝ F (x,v)) :
    HasDerivAt (fun z => height F z v) (dx F (x,v)) x := by
  have h₁ : HasDerivAt (fun z => (z,v)) ((1,0) : Plane) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x v)
  exact h.hasFDerivAt.snd.comp_hasDerivAt x h₁

theorem deriv_v {F : Plane → Plane} (x v : ℝ) (h : DifferentiableAt ℝ F (x,v)) :
    HasDerivAt (height F x) (fderiv ℝ F (x,v) (0,1)).2 v := by
  have h₁ : HasDerivAt (fun z => (x,z)) ((0,1) : Plane) v :=
    (hasDerivAt_const v x).prodMk (hasDerivAt_id' v)
  exact h.hasFDerivAt.snd.comp_hasDerivAt v h₁

theorem small {v : ℝ} (hv : v ∈ W) : |u v| ≤ 1/20 := by
  unfold u
  apply abs_le.mpr
  constructor <;> linarith [hv.1,hv.2]

theorem base {x v : ℝ} (hx : x ∈ I) (hv : v ∈ W) :
    family (1/2) (x,v) = (1/2-u v,x-1/2+(u v)^2) := by
  have h := gate (1/2) x (u v) hx (small hv)
  rwa [show 1/2+6*u v/5 = v by unfold u; ring] at h

theorem base_dx {x v : ℝ} (hx : x ∈ I) (hv : v ∈ W) :
    dx (family (1/2)) (x,v) = 1 := by
  have hc : Continuous (fun z : ℝ => dx (family (1/2)) (z,v)) := by
    have h : Continuous (fun z : ℝ => fderiv ℝ (⇑(family (1/2))) (z,v)) :=
      state.deriv.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact (h.clm_apply continuous_const).snd
  have hsub : closure J ⊆ {z | dx (family (1/2)) (z,v) = 1} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    intro z hz
    have h₁ := deriv_x z v (state.diff (1/2) (z,v))
    have h₂ : HasDerivAt (fun a => height (family (1/2)) a v) 1 z := by
      apply ((((hasDerivAt_id' z).sub_const (1/2)).add_const ((u v)^2))).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hz.1 hz.2] with a ha
      exact congrArg Prod.snd (base ha hv)
    exact h₁.unique h₂
  rw [closure_Ioo zero_ne_one] at hsub
  exact hsub hx

def Good (F : Plane → Plane) (p : Plane) : Prop :=
  (F p).1 ∈ Ioo (1/3:ℝ) (2/3) ∧
  |(F p).2 - (p.1-1/2+(u p.2)^2)| < 1/1000 ∧
  dx F p ∈ Ioo (9/10:ℝ) (11/10)

theorem base_good {p : Plane} (hp : p ∈ I ×ˢ W) : Good (family (1/2)) p := by
  obtain ⟨x,v⟩ := p
  unfold Good
  rw [base hp.1 hp.2,base_dx hp.1 hp.2]
  have h := abs_le.mp (small hp.2)
  refine ⟨?_,by norm_num,by constructor <;> norm_num⟩
  constructor <;> dsimp <;> linarith

variable {r : ℕ} (hr : 1 ≤ r)
include hr

theorem open_good : IsOpen {z : CrDiffeo r Plane × Plane | Good z.1 z.2} := by
  have hf := CrDiffeo.stateC1 (X := Plane) hr
  have hc : Continuous (fun z : CrDiffeo r Plane × Plane => dx z.1 z.2) :=
    (hf.deriv.clm_apply continuous_const).snd
  have hu : Continuous (fun z : CrDiffeo r Plane × Plane => z.2.1-1/2+(u z.2.2)^2) := by
    unfold u
    fun_prop
  exact (isOpen_Ioo.preimage hf.joint.fst).inter
    ((isOpen_lt (hf.joint.snd.sub hu).abs continuous_const).inter (isOpen_Ioo.preimage hc))

theorem near : ∀ᶠ F : CrDiffeo r Plane in 𝓝 (curve r (1/2)), ∀ p ∈ I ×ˢ W, Good F p := by
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro p hp
  have hm : (curve r (1/2),p) ∈ {z : CrDiffeo r Plane × Plane | Good z.1 z.2} := base_good hp
  exact (open_good hr).mem_nhds hm

variable {F : CrDiffeo r Plane}
variable (hg : ∀ p ∈ I ×ˢ W, Good F p)
include hg

theorem secants {x z v : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hxz : x ≤ z) (hv : v ∈ W) :
    9/10*(z-x) ≤ height F z v-height F x v ∧
    height F z v-height F x v ≤ 11/10*(z-x) := by
  rcases hxz.eq_or_lt with rfl|hlt
  · simp
  have hd (w : ℝ) := deriv_x w v ((CrDiffeo.stateC1 hr).diff F (w,v))
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun w => height F w v)
    (fun w => dx F (w,v)) hlt (fun w _ => (hd w).continuousAt.continuousWithinAt)
    (fun w _ => hd w)
  have hc' : c ∈ I := ⟨hx.1.trans hc.1.le,hc.2.le.trans hz.2⟩
  have h := (hg (c,v) ⟨hc',hv⟩).2.2
  rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he]
  exact ⟨mul_le_mul_of_nonneg_right h.1.le (sub_nonneg.mpr hlt.le),
    mul_le_mul_of_nonneg_right h.2.le (sub_nonneg.mpr hlt.le)⟩

omit hr in
theorem height_bounds {x v : ℝ} (hx : x ∈ I) (hv : v ∈ W) :
    x-1/2+(u v)^2-1/1000 < height F x v ∧
    height F x v < x-1/2+(u v)^2+1/1000 := by
  have he : |height F x v - (x-1/2+(u v)^2)| < 1/1000 := (hg (x,v) ⟨hx,hv⟩).2.1
  have h := abs_lt.mp he
  constructor <;> linarith

def graphs : MovingGraphs thirds.presentation.frame fifths.presentation.frame (11/25) (14/25) where
  U := height F
  S y _ := y
  a := 9/10
  A := 11/10
  b := 1
  B := 1
  ha := by norm_num
  hA := by norm_num
  hb := zero_lt_one
  hB := zero_lt_one
  order := le_rfl
  span := by norm_num
  du x _ v _ := (deriv_v x v ((CrDiffeo.stateC1 hr).diff F (x,v))).differentiableAt
  ds y _ _ _ := differentiableAt_const y
  usec x hx z hz hxz v hv := secants hr hg (within hx) (within hz) hxz hv
  ssec := by intros; simp
  valley := by
    intro x hx y _
    have hx' : x ∈ I := thirds.presentation.frame.bounded hx
    have hc := (height_bounds hg hx' (show (1/2:ℝ) ∈ W by constructor <;> norm_num)).2
    have hl := (height_bounds hg hx' (show (11/25:ℝ) ∈ W by constructor <;> norm_num)).1
    have hu := (height_bounds hg hx' (show (14/25:ℝ) ∈ W by constructor <;> norm_num)).1
    unfold u at hc hl hu
    refine ⟨1/2,by constructor <;> norm_num,?_,?_⟩ <;> linarith

theorem center_estimate {x y : ℝ} (hx : x ∈ K thirds) (hy : y ∈ K fifths) :
    x-y-1/2-1/1000 < (graphs hr hg).value x y ∧
    (graphs hr hg).value x y < x-y-1/2+1/1000 := by
  obtain ⟨v,hv,he,hmin,_⟩ := (graphs hr hg).minimum hx hy
  change height F x v - y = _ at he
  have hm : (1/2:ℝ) ∈ W := by constructor <;> norm_num
  have hc : (graphs hr hg).value x y ≤ height F x (1/2)-y := hmin _ hm
  have hu := (height_bounds hg (within hx) hm).2
  have hl := (height_bounds hg (within hx) (Ioo_subset_Icc_self hv)).1
  unfold u at hu
  constructor <;> linarith [sq_nonneg (u v)]

theorem touches : (graphs hr hg).Touch := by
  apply (graphs hr hg).touch 1 2 (by norm_num) (by norm_num) thirds_thick fifths_thick
  · change (1:ℝ) ≤ ((1:ℝ)⁻¹*(9/10)/(1⁻¹*(11/10))*1)*2
    norm_num
  · exact (center_estimate hr hg (zero_K thirds) (zero_K fifths)).2.trans (by norm_num)
  · have h : (1:ℝ) ∈ K thirds := thirds.presentation.frame.hi_mem
    exact lt_trans (by norm_num : (0:ℝ) < 1-0-1/2-1/1000)
      (center_estimate hr hg h (zero_K fifths)).1
  · have h : (1:ℝ) ∈ K thirds := thirds.presentation.frame.hi_mem
    have k : (1:ℝ) ∈ K fifths := fifths.presentation.frame.hi_mem
    exact (center_estimate hr hg h k).2.trans (by norm_num)

end Gate

/-- The gate persists for arbitrary nearby Cʳ maps. The input is in
the gap between the two horizontal strips and the output belongs to the
gap between the two vertical strips. -/
theorem gate_neighborhood_gap {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ F : CrDiffeo r Plane in 𝓝 (curve r (1/2)), ∃ x ∈ K thirds, ∃ y ∈ K fifths,
      ∃ v ∈ Ioo (2/5:ℝ) (3/5), ∃ a ∈ Ioo (1/3:ℝ) (2/3),
        F (x,v) = (a,y) ∧ (fderiv ℝ (⇑F) (x,v) (0,1)).2 = 0 := by
  filter_upwards [Gate.near hr] with F hg
  obtain ⟨x,hx,y,hy,v,hv,he,hd,_⟩ := Gate.touches hr hg
  have h₁ : v ∈ Ioo (2/5:ℝ) (3/5) := by constructor <;> linarith [hv.1,hv.2]
  have h₂ := (hg (x,v) ⟨within hx,Ioo_subset_Icc_self hv⟩).1
  refine ⟨x,hx,y,hy,v,h₁,_,h₂,Prod.ext rfl he,?_⟩
  change deriv (Gate.height F x) v = deriv (fun _ => y) v at hd
  exact (Gate.deriv_v x v ((CrDiffeo.stateC1 hr).diff F (x,v))).deriv.symm.trans
    (hd.trans (hasDerivAt_const v y).deriv)

theorem gate_neighborhood {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ F : CrDiffeo r Plane in 𝓝 (curve r (1/2)), ∃ x ∈ K thirds, ∃ y ∈ K fifths, ∃ v ∈ J,
      ∃ a ∈ Ioo (1/3:ℝ) (2/3),
        F (x,v) = (a,y) ∧ (fderiv ℝ (⇑F) (x,v) (0,1)).2 = 0 := by
  filter_upwards [gate_neighborhood_gap hr] with F hF
  obtain ⟨x,hx,y,hy,v,hv,h⟩ := hF
  exact ⟨x,hx,y,hy,v,by constructor <;> linarith [hv.1,hv.2],h⟩


end LinkedHorseshoe
