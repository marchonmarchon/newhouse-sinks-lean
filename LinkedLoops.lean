import LinkedAmbient
import TailCharts
import OpenDomain

/-!
# The folded horseshoe in the closure of chart loops

A pair of eventually-zero Cantor addresses specifies a finite orbit
from the unstable axis to the stable axis. The derivative sends the
unstable direction to the stable direction. On both ends geometrically
decaying tails give the data for the local saddle charts. Thus the
whole linkage interval maps into the ambient closure of the loop set.
-/

noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts
open Newhouse

/-- The exact strip differential extends to boundary addresses. -/
theorem cross_jet (d : ℝ) (w : List Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasFDerivAt ((⇑(family d))^[w.length]) (linear w.length)
      (x,fifths.toBranches.word w y) := by
  have hw : Continuous (fifths.toBranches.word w) := by
    induction w with
    | nil => exact continuous_id
    | cons b w ih =>
      change Continuous (fun z : ℝ => (if b then 3/5 else 0)+2/5*fifths.toBranches.word w z)
      fun_prop
  let B := fun p : Plane => (p.1,fifths.toBranches.word w p.2)
  have hB : Continuous B := continuous_fst.prodMk (hw.comp continuous_snd)
  let D := fun p : Plane => fderiv ℝ ((⇑(family d))^[w.length]) (B p)
  have hc : Continuous D := (state.iterate w.length).deriv.comp (continuous_const.prodMk hB)
  have hsub : closure square ⊆ {p | D p = linear w.length} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    intro p hp
    exact (itinerary d w hp.1 hp.2).2.1.fderiv
  have hxy : (x,y) ∈ closure square := by
    rw [closure_prod_eq,closure_Ioo zero_ne_one]
    exact ⟨hx,hy⟩
  have he : D (x,y) = linear w.length := hsub hxy
  rw [← he]
  exact ((state.iterate w.length).diff d _).hasFDerivAt

theorem gate_jet (d : ℝ) {x : ℝ} (hx : x ∈ I) :
    HasFDerivAt (⇑(family d)) gateD (x,1/2) := by
  let D := fun t : ℝ => fderiv ℝ (⇑(family d)) (t,1/2)
  have hc : Continuous D :=
    state.deriv.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hsub : closure J ⊆ {t | D t = gateD} :=
    closure_minimal (fun t ht => (gate_derivative d ht).fderiv) (isClosed_eq hc continuous_const)
  rw [closure_Ioo zero_ne_one] at hsub
  have he : D x = gateD := hsub hx
  rw [← he]
  exact (state.diff d _).hasFDerivAt

/-- The two finite words describe the incoming and outgoing legs of
one orbit. Their lengths are independent. -/
theorem excursion {x y : ℝ} (hx : x ∈ ends thirds) (hy : y ∈ ends fifths) :
    ∃ a ∈ J, ∃ v ∈ J, ∃ k : ℕ, 0 < k ∧
      (⇑(family (x-y)))^[k] (0,v) = (a,0) ∧
      (fderiv ℝ ((⇑(family (x-y)))^[k]) (0,v) (0,1)).2 = 0 := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  let d := x-y
  let F : Plane → Plane := family d
  let v := fifths.toBranches.word s.reverse (1/2)
  let a := thirds.toBranches.word t.reverse (1/2)
  have hxI : x ∈ I := hs ▸ thirds.toBranches.word_maps s zero_mem
  have h₁ : F^[s.reverse.length] (0,v) = (x,1/2) := by
    simpa only [List.reverse_reverse, hs] using crosses d s.reverse zero_mem (inside half)
  have h₂ : F (x,1/2) = (1/2,y) := by
    have h := gate (x-y) x 0 hxI (by norm_num)
    change family (x-y) (x,1/2) = (1/2,y)
    simpa using h
  have h₃ : F^[t.length] (1/2,y) = (a,0) := by
    rw [← ht]
    exact crosses d t (inside half) zero_mem
  have j₁ : HasFDerivAt (F^[s.reverse.length]) (linear s.reverse.length) (0,v) :=
    cross_jet d s.reverse zero_mem (inside half)
  have j₂ : HasFDerivAt F gateD (F^[s.reverse.length] (0,v)) := by
    rw [h₁]
    exact gate_jet d hxI
  have j₃ : HasFDerivAt (F^[t.length]) (linear t.length) ((F ∘ F^[s.reverse.length]) (0,v)) := by
    rw [comp_apply,h₁,h₂,← ht]
    exact cross_jet d t (inside half) zero_mem
  refine ⟨a,word_maps thirds t.reverse half,v,word_maps fifths s.reverse half,
    t.length+(s.reverse.length+1),by omega,?_,?_⟩
  · change F^[t.length+(s.reverse.length+1)] (0,v) = _
    rw [iterate_add_apply,iterate_succ_apply',h₁,h₂,h₃]
  · change (fderiv ℝ (F^[t.length+(s.reverse.length+1)]) (0,v) (0,1)).2 = 0
    rw [iterate_add,iterate_succ', (j₃.comp (0,v) (j₂.comp (0,v) j₁)).fderiv]
    simp [linear,QuadraticBirth.diagonal,gateD]

private theorem lower_jet (d : ℝ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasFDerivAt (⇑(family d)) (linear 1) (x,2/5*y) := by
  have h := cross_jet d [false] hx hy
  change HasFDerivAt (⇑(family d)) (linear 1) (x,0+2/5*y) at h
  rwa [zero_add] at h

private theorem scale_mem {r z : ℝ} (hr : r ∈ I) (hz : z ∈ I) (i : ℕ) : r^i*z ∈ I :=
  ⟨mul_nonneg (pow_nonneg hr.1 i) hz.1,
    (mul_le_of_le_one_left hz.1 (pow_le_one₀ hr.1 hr.2)).trans hz.2⟩

/-- The tails stay on the linear axes. All tangency data are deduced
from the affine strips and the quadratic gate of the same map. -/
theorem tails {x y : ℝ} (hx : x ∈ ends thirds) (hy : y ∈ ends fifths) :
    Nonempty (TangencyTails (⇑(family (x-y)))) := by
  obtain ⟨a,ha,v,hv,k,hk,hl,ht⟩ := excursion hx hy
  have ha' := scale_mem (show (1/3:ℝ) ∈ I by constructor <;> norm_num) (inside ha)
  have hv' := scale_mem (show (2/5:ℝ) ∈ I by constructor <;> norm_num) (inside hv)
  refine ⟨⟨fun i => (1/3)^i*a,fun i => (2/5)^i*v,k,hk,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ha.1.ne'
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/3 by norm_num)
      (by norm_num)).mul_const a
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2/5 by norm_num)
      (by norm_num)).mul_const v
  · intro i
    dsimp only
    rw [bottom (x-y) _ _ (ha' i).2 (by norm_num),pow_succ]
    apply Prod.ext <;> dsimp <;> ring
  · intro i
    have h : (2/5:ℝ)^(i+1)*v ≤ 2/5 := by
      rw [pow_succ',mul_assoc]
      exact mul_le_of_le_one_right (by norm_num) (hv' i).2
    rw [bottom (x-y) _ _ (by norm_num) h,pow_succ]
    apply Prod.ext <;> dsimp <;> ring
  · intro i u
    have h := (lower_jet (x-y) (ha' i) zero_mem).fderiv
    rw [mul_zero] at h
    rw [h]
    simp [linear,QuadraticBirth.diagonal]
  · intro i u
    dsimp only
    rw [pow_succ',mul_assoc,(lower_jet (x-y) zero_mem (hv' i)).fderiv]
    simp [linear,QuadraticBirth.diagonal]
  · simpa using hl
  · simpa using ht

/-- An excursion between the axes, together with its tails, yields a
chart loop for each finite order of the ambient topology. -/
theorem in_loops (r : ℕ) {x y : ℝ} (hx : x ∈ ends thirds) (hy : y ∈ ends fifths) :
    curve r (x-y) ∈ CrDiffeo.loops r Plane ℝ := by
  obtain ⟨T⟩ := tails hx hy
  let d := x-y
  let A := (1/3:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hc : ContDiff ℝ 1 (⇑(family d)) := (curve 1 d).regular
  have hc₂ : ContDiffAt ℝ 2 (⇑(family d)) 0 := (curve 2 d).regular.contDiffAt
  have h₁ : ∀ᶠ z in 𝓝 (0:ℝ), (family d (0,z)).1 = 0 := by
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 2/5 by norm_num)] with z hz
    rw [bottom d _ _ (by norm_num) hz.le]
    norm_num
  have h₂ : ∀ᶠ z in 𝓝 (0:ℝ), (family d (z,0)).2 = 0 := by
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)] with z hz
    rw [bottom d _ _ hz.le (by norm_num)]
    norm_num
  have h₀ : ∀ p, fderiv ℝ (⇑(family d)) 0 p = (A p.1,5/2*p.2) := by
    intro p
    rw [(derivative d).fderiv]
    rfl
  have hd : ‖A‖ * |(5/2:ℝ)| < 1 := by
    unfold A
    rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs]
    norm_num
  obtain ⟨_,C,_⟩ := (T.chart_loops hc hc₂ h₁ h₂ h₀ (by norm_num) hd).exists
  exact ⟨C⟩

/-- Every parameter of the closed linkage interval belongs to the
ambient closure. This conclusion does not assert interior membership. -/
theorem in_closure_loops (r : ℕ) {d : ℝ} (hd : d ∈ Icc (-1:ℝ) 1) :
    curve r d ∈ closure (CrDiffeo.loops r Plane ℝ) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := linked hd
  refine mem_closure_iff.mpr ?_
  intro V hV hv
  have hp := hV.preimage (continuous_curve r)
  obtain ⟨x',hx',he⟩ := mem_closure_iff.mp (ends_dense hx) _
    (hp.preimage (show Continuous (fun z : ℝ => z-y) by fun_prop)) hv
  obtain ⟨y',hy',hf⟩ := mem_closure_iff.mp (ends_dense hy) _
    (hp.preimage (show Continuous (fun z : ℝ => x'-z) by fun_prop)) hx'
  exact ⟨curve r (x'-y'),hy',in_loops r he hf⟩


end LinkedHorseshoe
