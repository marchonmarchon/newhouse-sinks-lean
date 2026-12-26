import ChartTransport
import SmallSaddle

/-!
# Rescaling a saddle chart given only as a germ

The chart is required to be a local inverse near the saddle. Shrinking
its domain makes the coordinate change and the nonlinear saddle bounds
valid simultaneously on the closed unit box.
-/

noncomputable section
open Function Filter Topology
namespace Newhouse
open SaddleBlock

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : Y → Y} {g : E × ℝ → E × ℝ}

/-- Coordinates around a saddle and its local representation. -/
structure GermChart (f : Y → Y) (g : E × ℝ → E × ℝ) where
  put : E × ℝ → Y
  get : Y → E × ℝ
  jet : ContDiffAt ℝ 1 put 0
  invJet : ContDiffAt ℝ 1 get (put 0)
  left : ∀ᶠ z in 𝓝 0, get (put z) = z
  right : ∀ᶠ y in 𝓝 (put 0), put (get y) = y
  motion : ∀ᶠ z in 𝓝 0, f (put z) = put (g z)

namespace GermChart

/-- In coordinates, the motion is the chart representation of the
ambient map by composition. It suffices to impose invertibility locally. -/
def of_fixed (put : E × ℝ → Y) (get : Y → E × ℝ)
    (hp : ContDiffAt ℝ 1 put 0) (hq : ContDiffAt ℝ 1 get (put 0))
    (hl : ∀ᶠ z in 𝓝 0, get (put z) = z)
    (hr : ∀ᶠ y in 𝓝 (put 0), put (get y) = y)
    (hf : ContinuousAt f (put 0)) (hs : f (put 0) = put 0) :
    GermChart f (get ∘ f ∘ put) where
  put := put
  get := get
  jet := hp
  invJet := hq
  left := hl
  right := hr
  motion := by
    have ht : Tendsto (fun z => f (put z)) (𝓝 0) (𝓝 (put 0)) := by
      simpa only [hs] using hf.tendsto.comp hp.continuousAt.tendsto
    exact (ht.eventually hr).mono (fun _ h => h.symm)

variable (C : GermChart f g)

/-- The unit box in the new coordinates is a physical box of radius δ
in the original chart coordinates. -/
theorem models :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ D : LocalModel f (zoom g δ),
      D.put = (fun z => C.put (δ • z)) ∧ D.get = (fun y => δ⁻¹ • C.get y) := by
  have h : ∀ᶠ z in 𝓝 (0 : E × ℝ), ContDiffAt ℝ 1 C.put z ∧
      ContDiffAt ℝ 1 C.get (C.put z) ∧
      (∀ᶠ x in 𝓝 z, C.get (C.put x) = x) ∧
      (∀ᶠ y in 𝓝 (C.put z), C.put (C.get y) = y) ∧
      (∀ᶠ x in 𝓝 z, f (C.put x) = C.put (g x)) := by
    exact (C.jet.eventually (by simp)).and
      ((C.jet.continuousAt.eventually (C.invJet.eventually (by simp))).and
        (C.left.eventually_nhds.and
          ((C.jet.continuousAt.eventually C.right.eventually_nhds).and
            C.motion.eventually_nhds)))
  filter_upwards [uniform_nhds h, (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))]
    with δ hd hp
  have hδ : δ ≠ 0 := ne_of_gt hp
  have hscale : ContDiff ℝ 1 (fun z : E × ℝ => δ • z) := contDiff_id.const_smul δ
  refine ⟨⟨fun z => C.put (δ • z),fun y => δ⁻¹ • C.get y,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro z hz
    exact (hd z hz).1.comp z hscale.contDiffAt
  · intro z hz
    exact (hd z hz).2.1.const_smul δ⁻¹
  · intro z hz
    filter_upwards [(hscale.continuous.tendsto z).eventually (hd z hz).2.2.1] with x hx
    rw [hx,inv_smul_smul₀ hδ]
  · intro z hz
    filter_upwards [(hd z hz).2.2.2.1] with y hy
    rw [smul_inv_smul₀ hδ,hy]
  · intro z hz
    filter_upwards [(hscale.continuous.tendsto z).eventually (hd z hz).2.2.2.2] with x hx
    rw [hx,zoom,smul_inv_smul₀ hδ]

/-- One scale works for the coordinate change and all lengths of passage. -/
theorem saddle_models {A : E →L[ℝ] E} {γ : ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hx : ∀ᶠ y in 𝓝 (0 : ℝ), (g (0,y)).1 = 0)
    (hy : ∀ᶠ x in 𝓝 (0 : E), (g (x,0)).2 = 0)
    (h0 : ∀ v, fderiv ℝ g 0 v = (A v.1, γ * v.2))
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Nonempty (SaddleBlock (zoom g δ)) ∧
      ∃ D : LocalModel f (zoom g δ),
        D.put = (fun z => C.put (δ • z)) ∧ D.get = (fun y => δ⁻¹ • C.get y) :=
  (small_zoom hg hx hy h0 hexp hdiss).and C.models

end GermChart
end Newhouse

