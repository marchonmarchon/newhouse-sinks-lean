import AxisChart
import PhysicalLoop

/-!
# A chart loop from tangency to the original invariant graphs

A common rescaling appears in both tangent vectors and cancels
under the derivative of the inverse chart.
-/

noncomputable section
open Function Filter Topology
namespace Newhouse.InvariantGraphs
open SaddleBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → E × ℝ} (S : InvariantGraphs f)

private theorem line_tangents {δ : ℝ} {g : E × ℝ → E × ℝ} (C : LocalModel f g)
    (hp : C.put = fun z => S.put (δ • z))
    (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hs : DifferentiableAt ℝ S.stable (δ • a))
    (hu : DifferentiableAt ℝ S.unstable (δ • v)) (ξ : E) :
    fderiv ℝ C.put (a,0) (ξ,0) = δ • (ξ,fderiv ℝ S.stable (δ • a) ξ) ∧
    fderiv ℝ C.put (0,v) (0,1) = δ • (fderiv ℝ S.unstable (δ • v) 1,(1:ℝ)) := by
  have ha' : ‖(a,(0:ℝ))‖ ≤ 1 := box.mpr ⟨ha,by simp⟩
  have hv' : ‖((0:E),v)‖ ≤ 1 := box.mpr ⟨by simp,hv⟩
  constructor
  · have h := ((C.jet _ ha').differentiableAt one_ne_zero).hasFDerivAt.comp
      (f := fun x : E => (x,(0:ℝ))) a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (0:ℝ))
    have h' := ((hasFDerivAt_id (𝕜 := ℝ) (δ • a)).prodMk hs.hasFDerivAt).comp a
      ((hasFDerivAt_id (𝕜 := ℝ) a).const_smul δ)
    have he : C.put ∘ (fun x : E => (x,(0:ℝ))) =
        (fun x : E => (id x, S.stable x)) ∘ (fun x => δ • id x) := by
      funext x
      change C.put (x,0) = (δ • x,S.stable (δ • x))
      rw [hp]
      change S.put (δ • x,δ • (0:ℝ)) = _
      rw [smul_zero,S.put_stable]
    rw [he] at h
    have hh := DFunLike.congr_fun (h.unique h') ξ
    change fderiv ℝ C.put (a,0) (ξ,0) =
      (δ • ξ,fderiv ℝ S.stable (δ • a) (δ • ξ)) at hh
    rw [hh,map_smul]
    rfl
  · have h := ((C.jet _ hv').differentiableAt one_ne_zero).hasFDerivAt.comp
      (f := fun y : ℝ => ((0:E),y)) v (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:E) v)
    have h' := (hu.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) (δ • v))).comp v
      ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul δ)
    have he : C.put ∘ (fun y : ℝ => ((0:E),y)) =
        (fun y : ℝ => (S.unstable y,id y)) ∘ (fun y => δ • id y) := by
      funext y
      change C.put (0,y) = (S.unstable (δ • y),δ • y)
      rw [hp]
      change S.put (δ • (0:E),δ • y) = _
      rw [smul_zero,S.put_unstable]
    rw [he] at h
    have hh := DFunLike.congr_fun (h.unique h') (1:ℝ)
    change fderiv ℝ C.put (0,v) (0,1) =
      (fderiv ℝ S.unstable (δ • v) (δ • (1:ℝ)),δ • (1:ℝ)) at hh
    rw [hh,map_smul]
    rfl

variable [CompleteSpace E]

/-- An actual transition tangent to the two graphs gives a chart loop.
The box radius is fixed before choosing either endpoint or the duration
of the excursion. The tangency equation is in the original coordinates. -/
theorem chart_loops {A : E →L[ℝ] E} {γ : ℝ}
    (hA : ∀ x, (fderiv ℝ f 0 (x,0)).1 = A x)
    (hγ : (fderiv ℝ f 0 (0,1)).2 = γ)
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : E) (v : ℝ) (k : ℕ),
      ‖a‖ ≤ r → ‖v‖ ≤ r → a ≠ 0 → 0 < k →
      f^[k] (S.unstable v,v) = (a,S.stable a) →
      (∃ ξ : E, fderiv ℝ (f^[k]) (S.unstable v,v)
        (fderiv ℝ S.unstable v 1,1) = (ξ,fderiv ℝ S.stable a ξ)) →
      ∃ D : ChartLoop E f, D.C.put (D.a,0) = (a,S.stable a) ∧
        D.C.put (0,D.v) = (S.unstable v,v) ∧ D.k = k := by
  have h := S.saddle_models hA hγ hexp hdiss
  obtain ⟨r,⟨⟨H⟩,M,hp,_⟩,hs,hu,hr⟩ := (h.and
    ((uniform_nhds (S.cs.eventually (by simp))).and
      ((uniform_nhds (S.cu.eventually (by simp))).and
        (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))).exists
  change 0 < r at hr
  refine ⟨r,hr,?_⟩
  rintro a v k ha hv ha0 hk hl ⟨ξ,ht⟩
  let x := r⁻¹ • a
  let y := r⁻¹ • v
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact ha
  have hy : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact hv
  have hx' : r • x = a := smul_inv_smul₀ hr.ne' a
  have hy' : r • y = v := smul_inv_smul₀ hr.ne' v
  have hq : M.put (x,0) = (a,S.stable a) := by
    rw [hp]
    change S.put (r • x,r • (0:ℝ)) = _
    rw [hx',smul_zero,S.put_stable]
  have hw : M.put (0,y) = (S.unstable v,v) := by
    rw [hp]
    change S.put (r • (0:E),r • y) = _
    rw [hy',smul_zero,S.put_unstable]
  refine ⟨⟨zoom S.motion r,M,H,x,y,k,hx,hy,smul_ne_zero (inv_ne_zero hr.ne') ha0,
    hk,?_,?_⟩,hq,hw,rfl⟩
  · rwa [hq,hw]
  · obtain ⟨dh,dv⟩ := S.line_tangents M hp x y hx hy
      ((hs x hx).differentiableAt (by norm_num)) ((hu y hy).differentiableAt (by norm_num)) ξ
    rw [hx'] at dh
    rw [hy'] at dv
    have hbox : ‖(x,(0:ℝ))‖ ≤ 1 := box.mpr ⟨hx,by simp⟩
    rw [hw,dv,map_smul,ht,←dh,M.dUndo hbox]

end Newhouse.InvariantGraphs

