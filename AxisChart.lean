import GermChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Simultaneous straightening of two local invariant graphs

The coordinate map adds the horizontal and vertical graph
parametrizations. Its derivative at zero is the identity, so the inverse
function theorem gives a C² local inverse. The two axes of the conjugate
map are invariant and its derivative at zero is unchanged.
-/

noncomputable section
open Function Filter Topology
namespace Newhouse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → E × ℝ}

/-- Local graph data at a fixed point. Invariance is only required as
a germ, so the forward image of a point on the expanding curve may
leave a chosen local box. -/
structure InvariantGraphs (f : E × ℝ → E × ℝ) where
  stable : E → ℝ
  unstable : ℝ → E
  fixed : f 0 = 0
  regular : ContDiffAt ℝ 2 f 0
  hs : stable 0 = 0
  hu : unstable 0 = 0
  cs : ContDiffAt ℝ 2 stable 0
  cu : ContDiffAt ℝ 2 unstable 0
  ds : HasFDerivAt stable (0 : E →L[ℝ] ℝ) 0
  du : HasFDerivAt unstable (0 : ℝ →L[ℝ] E) 0
  mapsStable : ∀ᶠ x in 𝓝 0, (f (x, stable x)).2 = stable (f (x, stable x)).1
  mapsUnstable : ∀ᶠ y in 𝓝 0, (f (unstable y, y)).1 = unstable (f (unstable y, y)).2

namespace InvariantGraphs

variable (S : InvariantGraphs f)

/-- The chart maps the coordinate axes onto the original graphs. -/
def put (z : E × ℝ) : E × ℝ := (z.1 + S.unstable z.2, z.2 + S.stable z.1)

@[simp] theorem put_stable (x : E) : S.put (x,0) = (x,S.stable x) := by
  simp [put,S.hu]

@[simp] theorem put_unstable (y : ℝ) : S.put (0,y) = (S.unstable y,y) := by
  simp [put,S.hs]

@[simp] theorem put_zero : S.put 0 = 0 := by
  simp [put,S.hs,S.hu]

theorem put_smooth : ContDiffAt ℝ 2 S.put 0 := by
  have hp : ContDiffAt ℝ 2 (@Prod.fst E ℝ) 0 := contDiff_fst.contDiffAt
  have hq : ContDiffAt ℝ 2 (@Prod.snd E ℝ) 0 := contDiff_snd.contDiffAt
  exact (hp.add (S.cu.comp 0 hq)).prodMk (hq.add (S.cs.comp 0 hp))

theorem put_derivative :
    HasFDerivAt S.put ((ContinuousLinearEquiv.refl ℝ (E × ℝ)) :
      E × ℝ →L[ℝ] E × ℝ) 0 := by
  have hp : HasFDerivAt (@Prod.fst E ℝ) (ContinuousLinearMap.fst ℝ E ℝ) 0 :=
    hasFDerivAt_fst
  have hq : HasFDerivAt (@Prod.snd E ℝ) (ContinuousLinearMap.snd ℝ E ℝ) 0 :=
    hasFDerivAt_snd
  have h := (hp.add (S.du.comp 0 hq)).prodMk (hq.add (S.ds.comp 0 hp))
  convert h using 1
  ext v <;> simp

variable [CompleteSpace E]

def get := S.put_smooth.localInverse S.put_derivative (by norm_num)

theorem get_smooth : ContDiffAt ℝ 2 S.get 0 := by
  have hh : ContDiffAt ℝ 2 S.get (S.put 0) :=
    S.put_smooth.to_localInverse S.put_derivative (by norm_num)
  rwa [S.put_zero] at hh

theorem get_derivative :
    HasFDerivAt S.get (ContinuousLinearMap.id ℝ (E × ℝ)) 0 := by
  have hd := S.put_smooth.hasStrictFDerivAt' S.put_derivative (by norm_num)
  have hh : HasFDerivAt S.get (ContinuousLinearMap.id ℝ (E × ℝ)) (S.put 0) :=
    hd.to_localInverse.hasFDerivAt
  rwa [S.put_zero] at hh

theorem left : ∀ᶠ z in 𝓝 0, S.get (S.put z) = z :=
  (S.put_smooth.hasStrictFDerivAt' S.put_derivative (by norm_num)).eventually_left_inverse

theorem right : ∀ᶠ z in 𝓝 (S.put 0), S.put (S.get z) = z :=
  (S.put_smooth.hasStrictFDerivAt' S.put_derivative (by norm_num)).eventually_right_inverse

def motion := S.get ∘ f ∘ S.put

def chart : GermChart f S.motion :=
  GermChart.of_fixed S.put S.get (S.put_smooth.of_le (by norm_num))
    (by rw [S.put_zero]; exact S.get_smooth.of_le (by norm_num)) S.left S.right
    (by rw [S.put_zero]; exact S.regular.continuousAt) (by rw [S.put_zero,S.fixed])

theorem motion_smooth : ContDiffAt ℝ 2 S.motion 0 := by
  have h : ContDiffAt ℝ 2 f (S.put 0) := by rw [S.put_zero]; exact S.regular
  have h' : ContDiffAt ℝ 2 S.get (f (S.put 0)) := by
    rw [S.put_zero,S.fixed]
    exact S.get_smooth
  exact h'.comp 0 (h.comp 0 S.put_smooth)

theorem motion_derivative : fderiv ℝ S.motion 0 = fderiv ℝ f 0 := by
  have h : HasFDerivAt f (fderiv ℝ f 0) (S.put 0) := by
    rw [S.put_zero]
    exact (S.regular.differentiableAt (by norm_num)).hasFDerivAt
  have h' : HasFDerivAt S.get (ContinuousLinearMap.id ℝ (E × ℝ)) (f (S.put 0)) := by
    rw [S.put_zero,S.fixed]
    exact S.get_derivative
  have hd := h'.comp 0 (h.comp 0 S.put_derivative)
  unfold motion
  rw [hd.fderiv]
  ext v <;> simp

omit [CompleteSpace E] in
private theorem tends : Tendsto (fun z => f (S.put z)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto S.put (𝓝 0) (𝓝 0) := by
    simpa only [S.put_zero] using S.put_smooth.continuousAt.tendsto
  simpa only [S.fixed] using S.regular.continuousAt.tendsto.comp h

theorem stable_axis : ∀ᶠ x in 𝓝 (0 : E), (S.motion (x,0)).2 = 0 := by
  have ht : Tendsto (fun x : E => f (S.put (x,0))) (𝓝 0) (𝓝 0) :=
    S.tends.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have h : Tendsto (fun x : E => ((f (S.put (x,0))).1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (((continuous_fst : Continuous (@Prod.fst E ℝ)).tendsto 0).comp ht).prodMk_nhds tendsto_const_nhds
  filter_upwards [S.mapsStable,h.eventually S.left] with x hs hl
  have he : f (S.put (x,0)) = S.put ((f (S.put (x,0))).1,0) := by
    simp only [S.put_stable]
    exact Prod.ext rfl hs
  change (S.get (f (S.put (x,0)))).2 = 0
  rw [he,hl]

theorem unstable_axis : ∀ᶠ y in 𝓝 (0 : ℝ), (S.motion (0,y)).1 = 0 := by
  have ht : Tendsto (fun y : ℝ => f (S.put (0,y))) (𝓝 0) (𝓝 0) :=
    S.tends.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have h : Tendsto (fun y : ℝ => ((0:E),(f (S.put (0,y))).2)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (((continuous_snd : Continuous (@Prod.snd E ℝ)).tendsto 0).comp ht)
  filter_upwards [S.mapsUnstable,h.eventually S.left] with y hu hl
  have he : f (S.put (0,y)) = S.put (0,(f (S.put (0,y))).2) := by
    simp only [S.put_unstable]
    exact Prod.ext hu rfl
  change (S.get (f (S.put (0,y)))).1 = 0
  rw [he,hl]

/-- Differentiating the invariant-axis identities yields both vanishing
off-diagonal blocks. The coordinates on the right use the original map. -/
theorem diagonal (v : E × ℝ) : fderiv ℝ S.motion 0 v =
    ((fderiv ℝ f 0 (v.1,0)).1, (fderiv ℝ f 0 (0,1)).2 * v.2) := by
  have hd : HasFDerivAt S.motion (fderiv ℝ f 0) 0 := by
    rw [← S.motion_derivative]
    exact (S.motion_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hs : (fderiv ℝ f 0 (v.1,0)).2 = 0 := by
    have h := hd.snd.comp (f := fun x : E => (x,(0:ℝ))) 0
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:E) (0:ℝ))
    have hh : HasFDerivAt (fun x : E => (S.motion (x,0)).2) (0 : E →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const 0 0).congr_of_eventuallyEq S.stable_axis
    exact DFunLike.congr_fun (h.unique hh) v.1
  have hu : (fderiv ℝ f 0 (0,1)).1 = 0 := by
    have h := hd.fst.comp (f := fun y : ℝ => ((0:E),y)) 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:E) (0:ℝ))
    have hh : HasFDerivAt (fun y : ℝ => (S.motion (0,y)).1) (0 : ℝ →L[ℝ] E) 0 :=
      (hasFDerivAt_const 0 0).congr_of_eventuallyEq S.unstable_axis
    exact DFunLike.congr_fun (h.unique hh) 1
  have he : fderiv ℝ f 0 v =
      fderiv ℝ f 0 (v.1,0) + v.2 • fderiv ℝ f 0 (0,1) := by
    rw [← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [S.motion_derivative,he]
  apply Prod.ext
  · change (fderiv ℝ f 0 (v.1,0)).1 + v.2 • (fderiv ℝ f 0 (0,1)).1 = _
    rw [hu,smul_zero,add_zero]
  · change (fderiv ℝ f 0 (v.1,0)).2 + v.2 * (fderiv ℝ f 0 (0,1)).2 = _
    rw [hs,zero_add,mul_comm]

open SaddleBlock

/-- Given expansion and sectional dissipation at the fixed point,
the graph chart gives a saddle block on every small enough box. -/
theorem saddle_models {A : E →L[ℝ] E} {γ : ℝ}
    (hA : ∀ x, (fderiv ℝ f 0 (x,0)).1 = A x)
    (hγ : (fderiv ℝ f 0 (0,1)).2 = γ)
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Nonempty (SaddleBlock (zoom S.motion δ)) ∧
      ∃ D : LocalModel f (zoom S.motion δ),
        D.put = (fun z => S.put (δ • z)) ∧ D.get = (fun y => δ⁻¹ • S.get y) := by
  refine S.chart.saddle_models S.motion_smooth S.unstable_axis S.stable_axis ?_ hexp hdiss
  intro v
  rw [S.diagonal,hA,hγ]

end InvariantGraphs
end Newhouse

