import NonlinearPass
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Straightened C² saddles give nonlinear saddle blocks

The hypotheses concern the derivative at the fixed point and the
invariance of the axes near it. The local Lipschitz estimate on the
first derivative is obtained from C² regularity. Subtracting on the
appropriate axis gives the two weighted off-diagonal estimates.
-/

noncomputable section
open Function Filter Topology Metric
namespace Newhouse.SaddleBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E →L[ℝ] E} {γ : ℝ} {f : E × ℝ → E × ℝ}

private theorem diagonal_norm (D : E × ℝ →L[ℝ] E × ℝ)
    (hD : ∀ v, D v = (A v.1, γ * v.2)) (hexp : 1 < |γ|)
    (hdiss : ‖A‖ * |γ| < 1) : ‖D‖ ≤ |γ| := by
  have hA : ‖A‖ ≤ |γ| := calc
    ‖A‖ ≤ ‖A‖ * |γ| := le_mul_of_one_le_right (norm_nonneg _) hexp.le
    _ ≤ |γ| := hdiss.le.trans hexp.le
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro v
  rw [hD,Prod.norm_def,Prod.norm_def]
  exact max_le ((A.le_opNorm _).trans
    (mul_le_mul hA (le_max_left _ _) (norm_nonneg _) (abs_nonneg _)))
    (by dsimp; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

private theorem row_bounds
    (D D₀ Dx Dy : E × ℝ →L[ℝ] E × ℝ) (z v : E × ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h0 : ∀ w, D₀ w = (A w.1, γ*w.2)) (hexp : 1 < |γ|)
    (hx : ∀ y : ℝ, (Dx (0,y)).1 = 0) (hy : ∀ x : E, (Dy (x,0)).2 = 0)
    (hl : ‖D - D₀‖ ≤ K) (hlx : ‖D - Dx‖ ≤ K * ‖z.1‖) (hly : ‖D - Dy‖ ≤ K * ‖z.2‖) :
    ‖(D v).1‖ ≤ (‖A‖ + K + K) * max ‖v.1‖ (‖z.1‖ * ‖v.2‖) ∧
    ‖v.2 - γ⁻¹ * (D v).2‖ ≤ (K + K) * max ‖v.2‖ (‖z.2‖ * ‖v.1‖) := by
  have diff (B : E × ℝ →L[ℝ] E × ℝ) (w : E × ℝ) {C : ℝ} (hb : ‖D-B‖ ≤ C) :
      ‖(D w).1 - (B w).1‖ ≤ C * ‖w‖ ∧ ‖(D w).2 - (B w).2‖ ≤ C * ‖w‖ := by
    have h := ((D-B).le_opNorm w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [Prod.norm_def] at h
    exact max_le_iff.mp h
  have hn₁ : ‖(v.1,(0 : ℝ))‖ = ‖v.1‖ := by simp [Prod.norm_def]
  have hn₂ : ‖((0 : E),v.2)‖ = ‖v.2‖ := by simp [Prod.norm_def]
  have he : D v = D (v.1,0) + D (0,v.2) := by rw [← map_add]; simp
  constructor
  · have h₁ : ‖(D (v.1,0)).1‖ ≤ (‖A‖ + K) * ‖v.1‖ := by
      have h := (diff D₀ (v.1,0) hl).1
      rw [h0,hn₁] at h
      rw [add_mul]
      have h' := norm_sub_norm_le (D (v.1,0)).1 (A v.1)
      dsimp at h
      linarith [A.le_opNorm v.1]
    have h₂ := (diff Dx (0,v.2) hlx).1
    rw [hx,sub_zero,hn₂,mul_assoc] at h₂
    rw [he,Prod.fst_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (add_nonneg (norm_nonneg _) hK)))
      (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)))
  · have h₁ := (diff Dy (v.1,0) hly).2
    rw [hy,sub_zero,hn₁,mul_assoc] at h₁
    have h₂ := (diff D₀ (0,v.2) hl).2
    rw [h0,hn₂] at h₂
    have h' : ‖(D v).2 - γ*v.2‖ ≤
        (K + K) * max ‖v.2‖ (‖z.2‖ * ‖v.1‖) := by
      rw [he, Prod.snd_add,add_sub_assoc,add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (h₁.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK))
        (h₂.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)))
    have hg : γ ≠ 0 := abs_pos.mp (zero_lt_one.trans hexp)
    rw [norm_sub_rev,show γ⁻¹ * (D v).2 - v.2 = γ⁻¹ * ((D v).2 - γ*v.2) by
      rw [mul_sub,←mul_assoc,inv_mul_cancel₀ hg,one_mul],norm_mul,norm_inv,Real.norm_eq_abs γ]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ hexp.le)).trans h'

/-- Rescaling by the same scalar in both coordinates preserves the
normed-space representation of every derivative. -/
def zoom (f : E × ℝ → E × ℝ) (δ : ℝ) (z : E × ℝ) : E × ℝ := δ⁻¹ • f (δ • z)

theorem zoom_derivative {δ : ℝ} (hδ : δ ≠ 0) (z : E × ℝ)
    (h : DifferentiableAt ℝ f (δ • z)) :
    HasFDerivAt (zoom f δ) (fderiv ℝ f (δ • z)) z := by
  have hd := (h.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul δ)).const_smul δ⁻¹
  have hh : δ⁻¹ • (fderiv ℝ f (δ • z)).comp
      (δ • ContinuousLinearMap.id ℝ (E × ℝ)) = fderiv ℝ f (δ • z) := by
    ext v <;> simp [hδ,smul_smul]
  rw [hh] at hd
  exact hd

private theorem of_lip {K : ℝ} (hK : 0 ≤ K)
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1)
    (hsmall : (‖A‖ + K + K) * (|γ| + K) < 1) (hinv : K + K + |γ⁻¹| < 1)
    (h0 : ∀ v, fderiv ℝ f 0 v = (A v.1, γ * v.2))
    (hx : ∀ y : ℝ, ‖y‖ ≤ 1 → ∀ᶠ y' in 𝓝 y, (f (0,y')).1 = 0)
    (hy : ∀ x : E, ‖x‖ ≤ 1 → ∀ᶠ x' in 𝓝 x, (f (x',0)).2 = 0)
    (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℝ f z)
    (hl : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ K * ‖z - w‖) :
    Nonempty (SaddleBlock f) := by
  have hzero (z : E × ℝ) (hz : ‖z‖ ≤ 1) :
      ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ K := by
    have h := hl z 0 hz (by simp)
    rw [sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hK hz)
  have rows (z : E × ℝ) (hz : ‖z‖ ≤ 1) (v : E × ℝ) :
      ‖(fderiv ℝ f z v).1‖ ≤ (‖A‖ + K + K) * max ‖v.1‖ (‖z.1‖ * ‖v.2‖) ∧
      ‖v.2 - γ⁻¹ * (fderiv ℝ f z v).2‖ ≤ (K + K) * max ‖v.2‖ (‖z.2‖ * ‖v.1‖) := by
    obtain ⟨h₁,h₂⟩ := box.mp hz
    have hx' : ‖((0 : E),z.2)‖ ≤ 1 := box.mpr ⟨by simp,h₂⟩
    have hy' : ‖(z.1,(0 : ℝ))‖ ≤ 1 := box.mpr ⟨h₁,by simp⟩
    refine row_bounds _ _ (fderiv ℝ f (0,z.2)) (fderiv ℝ f (z.1,0))
      z v hK h0 hexp ?_ ?_ (hzero z hz) ?_ ?_
    · intro y
      have hd := ((hf _ hx').hasFDerivAt.fst).comp z.2 (hasFDerivAt_prodMk_right 0 z.2)
      have he : HasFDerivAt (fun t : ℝ => (f (0,t)).1) (0 : ℝ →L[ℝ] E) z.2 :=
        (hasFDerivAt_const 0 z.2).congr_of_eventuallyEq (hx z.2 h₂)
      exact DFunLike.congr_fun (hd.unique he) y
    · intro x
      have hd := ((hf (z.1,0) hy').hasFDerivAt.snd).comp (f := fun t : E => (t,(0 : ℝ))) z.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 (0 : ℝ))
      have he : HasFDerivAt (fun t : E => (f (t,0)).2) (0 : E →L[ℝ] ℝ) z.1 :=
        (hasFDerivAt_const 0 z.1).congr_of_eventuallyEq (hy z.1 h₁)
      exact DFunLike.congr_fun (hd.unique he) x
    · simpa [Prod.norm_def] using hl z _ hz hx'
    · simpa [Prod.norm_def] using hl z _ hz hy'
  have hs := add_nonneg (add_nonneg (norm_nonneg A) hK) hK
  have hL : 1 ≤ |γ| + K := hexp.le.trans (le_add_of_nonneg_right hK)
  have hg : γ ≠ 0 := abs_pos.mp (zero_lt_one.trans hexp)
  refine ⟨⟨‖A‖ + K + K,|γ| + K,K + K,γ⁻¹,hs,
    (le_mul_of_one_le_right hs hL).trans_lt hsmall,zero_le_one.trans hL,hsmall,
    add_nonneg hK hK,inv_ne_zero hg,hinv,
    fun y h => (hx y h).self_of_nhds,fun x h => (hy x h).self_of_nhds,hf,?_,
    fun z hz v => (rows z hz v).1,fun z hz v => (rows z hz v).2⟩⟩
  intro z hz
  linarith [norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f 0),
    hzero z hz, diagonal_norm _ h0 hexp hdiss]

theorem uniform_nhds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Prop} (hp : ∀ᶠ x in 𝓝 (0 : X), p x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : X, ‖z‖ ≤ 1 → p (δ • z) := by
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with δ hδ hpos
  intro z hz
  apply hball
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (le_of_lt hpos)]
  exact (mul_le_of_le_one_right (le_of_lt hpos) hz).trans (le_of_lt hδ)

/-- At every sufficiently small positive scale, a straightened local C²
saddle with one expanding direction and sectional dissipation supplies
a nonlinear saddle block. Only the germ of the map at zero is used. -/
theorem small_zoom (hf : ContDiffAt ℝ 2 f 0)
    (hx : ∀ᶠ y in 𝓝 (0 : ℝ), (f (0,y)).1 = 0)
    (hy : ∀ᶠ x in 𝓝 (0 : E), (f (x,0)).2 = 0)
    (h0 : ∀ v, fderiv ℝ f 0 v = (A v.1, γ * v.2))
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Nonempty (SaddleBlock (zoom f δ)) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  obtain ⟨C,U,hU,hLip⟩ := hd.exists_lipschitzOnWith
  have hreg : ∀ᶠ z in 𝓝 (0 : E × ℝ), z ∈ U ∧ DifferentiableAt ℝ f z := by
    filter_upwards [hU,hf.eventually (by simp)] with z hz hd'
    exact ⟨hz,hd'.differentiableAt (by norm_num)⟩
  let k : ℝ → ℝ := fun δ => C * δ
  have hk : Continuous k := continuous_const.mul continuous_id
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), (‖A‖ + k δ + k δ) * (|γ| + k δ) < 1 := by
    have h : Continuous (fun δ => (‖A‖ + k δ + k δ) * (|γ| + k δ)) :=
      ((continuous_const.add hk).add hk).mul (continuous_const.add hk)
    exact (h.tendsto 0).eventually (gt_mem_nhds (by simpa [k] using hdiss))
  have hinv : ∀ᶠ δ in 𝓝 (0 : ℝ), k δ + k δ + |γ⁻¹| < 1 := by
    have h : Continuous (fun δ => k δ + k δ + |γ⁻¹|) := (hk.add hk).add continuous_const
    exact (h.tendsto 0).eventually (gt_mem_nhds (by simpa [k] using inv_lt_one_of_one_lt₀ hexp))
  filter_upwards [uniform_nhds hreg,uniform_nhds hx.eventually_nhds,
    uniform_nhds hy.eventually_nhds,hsmall.filter_mono nhdsWithin_le_nhds,
    hinv.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with δ hr h₁ h₂ hs hi hp
  change 0 < δ at hp
  have hder (z : E × ℝ) (hz : ‖z‖ ≤ 1) :=
    zoom_derivative hp.ne' z (hr z hz).2
  refine of_lip (K := k δ) (mul_nonneg C.coe_nonneg hp.le) hexp hdiss hs hi
    ?_ ?_ ?_ (fun z hz => (hder z hz).differentiableAt) ?_
  · intro v
    rw [(hder 0 (by simp)).fderiv,smul_zero]
    exact h0 v
  · intro y hy
    have ht := (continuous_const.smul continuous_id : Continuous (fun t : ℝ => δ • t)).tendsto y
    filter_upwards [ht.eventually (h₁ y hy)] with t ht'
    change (f (0,δ • t)).1 = 0 at ht'
    change δ⁻¹ • (f (δ • (0:E),δ • t)).1 = 0
    rw [smul_zero,ht',smul_zero]
  · intro x hx
    have ht := (continuous_const.smul continuous_id : Continuous (fun t : E => δ • t)).tendsto x
    filter_upwards [ht.eventually (h₂ x hx)] with t ht'
    change (f (δ • t,0)).2 = 0 at ht'
    change δ⁻¹ • (f (δ • t,δ • (0:ℝ))).2 = 0
    rw [smul_zero,ht',smul_zero]
  · intro z w hz hw
    rw [(hder z hz).fderiv,(hder w hw).fderiv]
    have h := hLip.dist_le_mul _ (hr z hz).1 _ (hr w hw).1
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,
      ← mul_assoc] at h
    exact h

end Newhouse.SaddleBlock

