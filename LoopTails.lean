import GermChart
import SaddleClosing

/-!
# Closing a homoclinic loop after extending its two tails

The local saddle inequalities are consequences of C² regularity and
sectional dissipation in straight coordinates. Extending the two tails
puts both endpoints of the excursion in the box selected by those
estimates. The original tangency propagates by the chain rule.
-/

noncomputable section
open Function Filter Topology Metric Set ClassicalNewhouse1996
namespace Newhouse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E × ℝ → E × ℝ} {δ : ℝ}
namespace SaddleBlock

theorem zoom_iterate (f : E × ℝ → E × ℝ) (hδ : δ ≠ 0) (n : ℕ) :
    (zoom f δ)^[n] = zoom (f^[n]) δ := by
  induction n with
  | zero =>
    funext x
    exact (inv_smul_smul₀ hδ x).symm
  | succ n ih =>
    funext x
    rw [iterate_succ_apply',ih,iterate_succ']
    simp only [zoom,comp_apply,smul_inv_smul₀ hδ]

/-- A homothety rescales the endpoints without changing the derivative
profile, since the two linear factors cancel. -/
theorem physical_pass [CompleteSpace E] (H : SaddleBlock (zoom f δ))
    (hf : ContDiff ℝ 1 f) (hδ : 0 < δ) (a : E) (v : ℝ)
    (ha : ‖a‖ ≤ δ) (hv : ‖v‖ ≤ δ) (ha0 : a ≠ 0) :
    Nonempty (Passage f (a,0) (0,v) (ContinuousLinearMap.snd ℝ E ℝ) (0,1)) := by
  have ha' : ‖δ⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hδ.le,inv_mul_le_iff₀ hδ,mul_one]
    exact ha
  have hv' : ‖δ⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hδ.le,inv_mul_le_iff₀ hδ,mul_one]
    exact hv
  obtain ⟨P⟩ := H.passage _ _ ha' hv' (smul_ne_zero (inv_ne_zero hδ.ne') ha0)
  have he (z : E × ℝ) (n : ℕ) :
      δ • (zoom f δ)^[n] z = f^[n] (δ • z) := by
    rw [zoom_iterate _ hδ.ne',zoom,smul_inv_smul₀ hδ.ne']
  have hq : δ • (δ⁻¹ • a,(0:ℝ)) = (a,0) := by
    exact Prod.ext (smul_inv_smul₀ hδ.ne' a) (smul_zero δ)
  have hw : δ • ((0:E),δ⁻¹ • v) = (0,v) := by
    exact Prod.ext (smul_zero δ) (smul_inv_smul₀ hδ.ne' v)
  let x (n : ℕ) := δ • P.x n
  have hj : passJac f x = passJac (zoom f δ) P.x := by
    funext n
    unfold passJac
    rw [zoom_iterate _ hδ.ne']
    exact (zoom_derivative hδ.ne' _ ((c1_iterate hf n).differentiable one_ne_zero _)).fderiv.symm
  refine ⟨⟨x,?_,?_,?_,P.normal,?_⟩⟩
  · rw [← hq]
    exact tendsto_const_nhds.smul P.entry
  · rw [← hw]
    exact (tendsto_const_nhds.smul P.exit).congr' (Eventually.of_forall fun n => he _ n)
  · obtain ⟨r,hr,ha⟩ := P.away
    refine ⟨δ*r,mul_pos hδ hr,?_⟩
    filter_upwards [ha] with n hn
    intro j hj hjn
    unfold x
    rw [← he,← hq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hδ.le,
      ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left (hn j hj hjn) hδ
  · rw [hj]
    exact P.profile

end SaddleBlock

/-- Stable and unstable tails in coordinates, with their invariant
tangent spaces along each half-orbit. The finite middle segment is an
iterate of the original map. -/
structure TangencyTails (f : E × ℝ → E × ℝ) where
  a : ℕ → E
  v : ℕ → ℝ
  k : ℕ
  positive : 0 < k
  off : ∀ i, a i ≠ 0
  entry : Tendsto a atTop (𝓝 0)
  exit : Tendsto v atTop (𝓝 0)
  stable : ∀ i, f (a i,0) = (a (i+1),0)
  unstable : ∀ i, f (0,v (i+1)) = (0,v i)
  dstable : ∀ i u, (fderiv ℝ f (a i,0) (u,0)).2 = 0
  dunstable : ∀ i t, (fderiv ℝ f (0,v (i+1)) (0,t)).1 = 0
  lands : f^[k] (0,v 0) = (a 0,0)
  tangent : (fderiv ℝ (f^[k]) (0,v 0) (0,1)).2 = 0

namespace TangencyTails
variable (T : TangencyTails f)

theorem forward (i j : ℕ) : f^[j] (T.a i,0) = (T.a (i+j),0) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,T.stable,Nat.add_assoc]

theorem longer (hf : ContDiff ℝ 1 f) (i : ℕ) :
    f^[i+T.k+i] (0,T.v i) = (T.a i,0) ∧
    (fderiv ℝ (f^[i+T.k+i]) (0,T.v i) (0,1)).2 = 0 := by
  have hd := hf.differentiable one_ne_zero
  induction i with
  | zero => simpa using And.intro T.lands T.tangent
  | succ i ih =>
    let n := i + T.k + i
    have he : i+1+T.k+(i+1) = n+1+1 := by unfold n; omega
    rw [he,iterate_succ',iterate_succ f n]
    obtain ⟨hloop,ht⟩ := ih
    change f^[n] (0,T.v i) = _ at hloop
    have h1 := (c1_iterate hf n).differentiable one_ne_zero
    have h2 : Differentiable ℝ (f^[n] ∘ f) := h1.comp hd
    constructor
    · simp only [comp_apply,T.unstable,hloop,T.stable]
    · rw [fderiv_comp _ (hd _) (h2 _),fderiv_comp _ (h1 _) (hd _)]
      let b := fderiv ℝ f (0,T.v (i+1)) (0,1)
      let d := fderiv ℝ (f^[n]) (0,T.v i) b
      have hb : b = b.2 • ((0,1) : E × ℝ) :=
        Prod.ext ((T.dunstable i 1).trans (smul_zero b.2).symm) (mul_one _).symm
      have hd0 : d.2 = 0 := by
        unfold d
        rw [hb,map_smul]
        change b.2 * (fderiv ℝ (f^[n]) (0,T.v i) (0,1)).2 = 0
        exact mul_eq_zero_of_right _ ht
      simp only [comp_apply,ContinuousLinearMap.comp_apply,T.unstable,hloop]
      change (fderiv ℝ f (T.a i,0) d).2 = 0
      exact (show d = (d.1,0) from Prod.ext rfl hd0) ▸ T.dstable i d.1

theorem no_period (i n : ℕ) (hn : 0 < n) : ¬ IsPeriodicPt f n (T.a i,0) := by
  intro hp
  have ht : Tendsto (fun j : ℕ => i + n*j) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_mul_of_pos_left j hn).trans (Nat.le_add_left _ _))
      tendsto_id
  have he : Tendsto (fun _ : ℕ => T.a i) atTop (𝓝 0) := by
    apply (T.entry.comp ht).congr'
    filter_upwards with j
    exact congrArg Prod.fst ((T.forward i (n*j)).symm.trans (hp.mul_const j).eq)
  exact T.off i (tendsto_nhds_unique tendsto_const_nhds he)

theorem misses (i k : ℕ) (hk : f^[k] (0,T.v i) = (T.a i,0)) :
    ∀ j, j < k → f^[j] (0,T.v i) ≠ (T.a i,0) := by
  intro j hj he
  apply T.no_period i (k-j) (Nat.sub_pos_of_lt hj)
  change f^[k-j] (T.a i,0) = (T.a i,0)
  rw [← he,← iterate_add_apply,Nat.sub_add_cancel hj.le,hk,he]

open LocalPerturbation SaddleBlock

variable [FiniteDimensional ℝ E] {F : (E × ℝ) ≃ₜ (E × ℝ)}
  (S : TangencyTails F)

/-- A single ball supports perturbations with all sufficiently large
least periods. Its center may be chosen arbitrarily far along the
stable tail. The perturbations act in the original coordinates. -/
theorem closes {A : E →L[ℝ] E} {γ : ℝ}
    (hf : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (h2 : ContDiffAt ℝ 2 F 0)
    (hx : ∀ᶠ y in 𝓝 (0 : ℝ), (F (0,y)).1 = 0)
    (hy : ∀ᶠ x in 𝓝 (0 : E), (F (x,0)).2 = 0)
    (h0 : ∀ v, fderiv ℝ F 0 v = (A v.1, γ * v.2))
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∀ᶠ i : ℕ in atTop, ∃ (χ : ContDiffBump (S.a i,(0:ℝ)))
      (b : ℕ → Param (E × ℝ)) (x : ℕ → E × ℝ),
      Tendsto b atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 (S.a i,0)) ∧
      ∀ᶠ n in atTop, LocalSink univ (shift χ (b n) ∘ F) (x n) ∧
        minimalPeriod (shift χ (b n) ∘ F) (x n) = n+(i+S.k+i) := by
  obtain ⟨δ,⟨H⟩,hδ⟩ := ((small_zoom h2 hx hy h0 hexp hdiss).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  filter_upwards [S.entry.eventually (closedBall_mem_nhds _ hδ),
    S.exit.eventually (closedBall_mem_nhds _ hδ)] with i h₁ h₂
  obtain ⟨P⟩ := H.physical_pass hf hδ (S.a i) (S.v i)
    (by simpa only [mem_closedBall,dist_zero_right] using h₁)
    (by simpa only [mem_closedBall,dist_zero_right] using h₂) (S.off i)
  obtain ⟨hl,ht⟩ := S.longer hf i
  have hk := S.positive
  obtain ⟨χ,b,hb,hs⟩ := P.closing hf hi (by omega : 0 < i+S.k+i) hl
    (S.misses i _ hl) ht
  exact ⟨χ,b,P.x,hb,P.entry,hs⟩

end TangencyTails
end Newhouse

