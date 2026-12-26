import ChartSmall
import ChartProduct

/-!
# Continuous global representatives for a chart family

Assume that a manifold diffeomorphism agrees in one chart with a fixed
Euclidean Cʳ diffeomorphism B on a closed ball. For every nearby map t
use the displacement from the identity to B⁻¹ ∘ t in coordinates,
cut it off inside the ball, and then apply B. Joint continuity of the
jets gives both uniform smallness in C¹ and continuity of the resulting
global diffeomorphisms in the compact-open Cʳ topology.
-/
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace T] {r : ℕ}

namespace Representative

theorem continuous_models {U : Set T} (G : U → CrDiffeo r E) {g : T → E → E}
    (he : ∀ t : U, (G t : E → E) = g t.val)
    (hj : ∀ t : U, ∀ x, JetAt r g (t.val,x)) : Continuous G := by
  rw [CrDiffeo.embedding_jets.isInducing.continuous_iff]
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun w : U × E => (w.1.val,w.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  change Continuous (fun w : U × E => iteratedFDeriv ℝ i.val (G w.1) w.2)
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro w
  exact ((hj w.1 w.2).jets _ i.property).comp_of_eq h.continuousAt rfl

variable [FiniteDimensional ℝ E] (c : OpenPartialHomeomorph M E) (B : CrDiffeo r E) {p : E}
    (χ : ContDiffBump p)

def disp (t : Maps r E M) (x : E) : E :=
  χ x • (B.homeo.symm (coord c c t x) - x)

def model (t : Maps r E M) (x : E) : E := B (x + disp c B χ t x)

theorem off (t : Maps r E M) (x : E) (hx : x ∉ closedBall p χ.rOut) :
    disp c B χ t x = 0 := by
  simp [disp,χ.zero_of_le_dist (lt_of_not_ge hx).le]

theorem model_on (t : Maps r E M) {x : E} (hx : x ∈ closedBall p χ.rIn) :
    model c B χ t x = coord c c t x := by
  simp [model,disp,χ.one_of_mem_closedBall hx]

variable [IsManifold 𝓘(ℝ,E) ∞ M]
    {c χ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hk : closedBall p χ.rOut ⊆ c.target)

include hc hk in
theorem displacement_jets {t : Maps r E M} (ht : valid c c (closedBall p χ.rOut) t) (x : E) :
    JetAt r (disp c B χ) (t,x) := by
  by_cases hx : x ∈ closedBall p χ.rOut
  · have hj := chartJets (t := t) hc hc (hk hx) (ht x hx)
    have h0 : JetAt r (fun _ : Maps r E M => (id : E → E)) (t,x) := .const contDiffAt_id
    let A := fun z : E × E => χ z.1 • (B.homeo.symm z.2 - z.1)
    have hA : ContDiff ℝ r A :=
      ((contDiff_infty.mp χ.contDiff r).comp contDiff_fst).smul
        ((B.inverse_regular.comp contDiff_snd).sub contDiff_fst)
    exact (JetAt.const (f := A) hA.contDiffAt).comp (h0.prodMk hj)
  · exact JetAt.zero_off isClosed_closedBall (off c B χ) hx

include hc hk in
theorem model_jets {t : Maps r E M} (ht : valid c c (closedBall p χ.rOut) t) (x : E) :
    JetAt r (model c B χ) (t,x) := by
  have hj := displacement_jets B hc hk (t := t) ht x
  have h0 : JetAt r (fun _ : Maps r E M => (id : E → E)) (t,x) := .const contDiffAt_id
  let A := fun z : E × E => B (z.1 + z.2)
  have hA : ContDiff ℝ r A := B.regular.comp (contDiff_fst.add contDiff_snd)
  exact (JetAt.const (f := A) hA.contDiffAt).comp (h0.prodMk hj)

end Representative
open Representative

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    {c : OpenPartialHomeomorph M E} {p : E}

/-- Global representatives on a chart ball, varying continuously in the
manifold diffeomorphism. The representatives equal B outside the larger
ball and agree with the chart expression on the smaller ball. -/
theorem exists_bump_model (hr : 1 ≤ r)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (χ : ContDiffBump p) (hk : closedBall p χ.rOut ⊆ c.target)
    (B : CrDiffeo r E) (hb : B '' closedBall p χ.rOut ⊆ c.target)
    (f : Maps r E M)
    (hf : ∀ x ∈ closedBall p χ.rOut, f (c.symm x) = c.symm (B x)) :
    ∃ U : Set (Maps r E M), IsOpen U ∧ ∃ h : f ∈ U, ∃ G : U → CrDiffeo r E,
      Continuous G ∧ G ⟨f,h⟩ = B ∧ ∀ t : U,
        (∀ x ∈ closedBall p χ.rIn, t.val (c.symm x) = c.symm (G t x) ∧ G t x ∈ c.target) ∧
        (∀ x ∉ closedBall p χ.rOut, G t x = B x) := by
  let K := closedBall p χ.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvalid : valid c c K f := by
    intro x hx
    rw [hf x hx]
    exact c.map_target (hb (mem_image_of_mem _ hx))
  have hv : ∀ᶠ t : Maps r E M in 𝓝 f, valid c c K t :=
    (test hc hc hK hk (t := f) hvalid one_pos).mono (fun _ h => h.1)
  have hz (x : E) : disp c B χ f x = 0 := by
    by_cases hx : x ∈ K
    · have he : coord c c f x = B x := by
        rw [coord, comp_apply, comp_apply, hf x hx, c.right_inv (hb (mem_image_of_mem _ hx))]
      simp [disp,he]
    · exact off c B χ f x hx
  have hu : ∀ᶠ t : Maps r E M in 𝓝 f, ContDiff ℝ r (disp c B χ t) := by
    filter_upwards [hv] with t ht
    exact contDiff_iff_contDiffAt.mpr
      (fun x => (displacement_jets B hc hk (t := t) ht x).reg.self_of_nhds)
  have hsmall := eventually_small_diffeo hr (u := disp c B χ) hK (off c B χ) hz hu
    (fun x _ => (displacement_jets B hc hk (t := f) hvalid x).derivative hr)
  have he : ∀ᶠ t : Maps r E M in 𝓝 f, valid c c K t ∧
      ∃ g : CrDiffeo r E, (g : E → E) = model c B χ t := by
    filter_upwards [hv,hsmall] with t ht ht'
    obtain ⟨H,hH,h₁,h₂⟩ := ht'
    refine ⟨ht,⟨H.trans B.homeo,B.regular.comp h₁,h₂.comp B.inverse_regular⟩,?_⟩
    change (B : E → E) ∘ H = _
    rw [hH]
    rfl
  obtain ⟨U,hU,ho,hfU⟩ := mem_nhds_iff.mp he
  have he' (t : U) : ∃ g : CrDiffeo r E, (g : E → E) = model c B χ t.val :=
    (hU t.property).2
  choose G hG using he'
  refine ⟨U,ho,hfU,G,continuous_models G hG
    (fun t x => model_jets B hc hk (t := t.val) (hU t.property).1 x),?_,?_⟩
  · apply CrDiffeo.ext
    intro x
    rw [hG]
    change model c B χ f x = B x
    rw [model,hz,add_zero]
  · intro t
    constructor
    · intro x hx
      have hV : valid c c K t.val := (hU t.property).1
      have hx' := hV x (closedBall_subset_closedBall χ.rIn_lt_rOut.le hx)
      rw [hG,model_on c B χ t.val hx]
      exact ⟨(c.left_inv hx').symm,c.map_source hx'⟩
    · intro x hx
      rw [hG,model,off c B χ t.val x hx,add_zero]

/-- A convenient fixed pair of radii for a model on the unit square. -/
theorem exists_chart_model (hr : 1 ≤ r)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hk : closedBall (0:E) 3 ⊆ c.target)
    (B : CrDiffeo r E) (hb : B '' closedBall (0:E) 3 ⊆ c.target)
    (f : Maps r E M)
    (hf : ∀ x ∈ closedBall (0:E) 3, f (c.symm x) = c.symm (B x)) :
    ∃ U : Set (Maps r E M), IsOpen U ∧ ∃ h : f ∈ U, ∃ G : U → CrDiffeo r E,
      Continuous G ∧ G ⟨f,h⟩ = B ∧
      ∀ t : U, ∀ x ∈ ball (0:E) 2, t.val (c.symm x) = c.symm (G t x) := by
  let χ : ContDiffBump (0:E) := ⟨2,5/2,by norm_num,by norm_num⟩
  have hK : closedBall (0:E) χ.rOut ⊆ closedBall 0 3 :=
    closedBall_subset_closedBall (show (5:ℝ)/2 ≤ 3 by norm_num)
  obtain ⟨U,hU,h,G,hG,h0,hm⟩ := exists_bump_model hr hc χ (hK.trans hk) B
    ((image_mono hK).trans hb) f (fun x hx => hf x (hK hx))
  exact ⟨U,hU,h,G,hG,h0,fun t x hx => ((hm t).1 x (ball_subset_closedBall hx)).1⟩

end Newhouse.ManifoldTarget
