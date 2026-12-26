import LoopTails
import TailCharts
import QuadraticContact
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# An explicit smooth homoclinic map with closing perturbations

The four-shear map at the contact parameter has two exact geometric
tails. We propagate the actual tangent through the fold and instantiate
the nonlinear passage and closing theorem for this fixed diffeomorphism.
-/

noncomputable section
open Newhouse LocalPerturbation ClassicalNewhouse1996
open Function Filter Topology Metric Set
namespace QuadraticBirth

private theorem contact_smooth {n : ℕ∞} : ContDiff ℝ n (smoothFamily 0) :=
  (smooth_family (n := n)).comp ((contDiff_const (c := (0:ℝ))).prodMk (contDiff_id (E := Plane)))

private theorem inverse_slice {n : ℕ∞} (F : ℝ → Plane ≃ Plane)
    (h : ContDiff ℝ n (fun w : ℝ × Plane => (F w.1).symm w.2)) :
    ContDiff ℝ n (F 0).symm :=
  h.comp ((contDiff_const (c := (0:ℝ))).prodMk (contDiff_id (E := Plane)))

private theorem contact_inverse_smooth {n : ℕ∞} : ContDiff ℝ n (smoothFamily 0).symm :=
  inverse_slice smoothFamily smooth_family_inverse

/-- The fixed, unperturbed map at the homoclinic contact. -/
def contactMap : Plane ≃ₜ Plane where
  toEquiv := smoothFamily 0
  continuous_toFun := (contact_smooth (n := 1)).continuous
  continuous_invFun := (contact_inverse_smooth (n := 1)).continuous

private theorem hmodel : Model contactMap (1/4) 2 (-2) 0 := smooth_model 0

private theorem linear_jet (x y : ℝ) (hx : |x| < 5/4) (hy : |y| < 3/4) :
    fderiv ℝ contactMap (x,y) = diagonal (1/4) 2 := by
  have ha : ∀ᶠ p : Plane in 𝓝 (x,y), |p.1| < 5/4 :=
    (continuous_fst.abs.tendsto (x,y)).eventually (gt_mem_nhds hx)
  have hb : ∀ᶠ p : Plane in 𝓝 (x,y), |p.2| < 3/4 :=
    (continuous_snd.abs.tendsto (x,y)).eventually (gt_mem_nhds hy)
  apply HasFDerivAt.fderiv
  apply (diagonal (1/4) 2).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [ha,hb] with p h₁ h₂
  exact hmodel.linear p.1 p.2 h₁.le h₂.le

/-- The unstable direction is sent exactly to the horizontal tangent. -/
theorem contactMap_fold :
    fderiv ℝ contactMap (0,1) (0,1) = (1/4,0) := by
  let φ := fun t : ℝ => ((0,1+t) : Plane)
  have hd : HasDerivAt φ (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).const_add 1)
  have hf : Differentiable ℝ contactMap := (contact_smooth (n := 1)).differentiable one_ne_zero
  have h := (hf (0,1)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [φ])
  have hu : HasDerivAt (contactMap ∘ φ) (1/4,0) 0 := by
    apply quadratic_unfolding.2.2.1.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 1/8)] with t ht
    have ht' : |1+t-1| ≤ 1/8 := by
      rw [add_sub_cancel_left]
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
      exact ht.le
    change contactMap (0,1+t) = _
    rw [hmodel.fold _ _ (by norm_num) ht']
    simp [unstableArc]
  exact h.unique hu

private theorem left_size (i : ℕ) : |(1/4 : ℝ)^i| < 5/4 := by
  rw [abs_pow]
  exact (pow_le_one₀ (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)

private theorem right_size (i : ℕ) : |(1/2 : ℝ)^(i+1)| < 3/4 := by
  rw [abs_pow,pow_succ]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (by norm_num))).trans_lt (by norm_num)

def contactTails : TangencyTails contactMap where
  a i := (1/4)^i
  v i := (1/2)^i
  k := 1
  positive := Nat.zero_lt_one
  off _ := by positivity
  entry := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exit := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  stable i := by
    rw [hmodel.linear _ _ (left_size i).le (by norm_num),pow_succ',mul_zero]
  unstable i := by
    rw [hmodel.linear _ _ (by norm_num) (right_size i).le,mul_zero,pow_succ',← mul_assoc]
    norm_num
  dstable i u := by
    rw [linear_jet _ _ (left_size i) (by norm_num)]
    exact mul_zero (2:ℝ)
  dunstable i t := by
    rw [linear_jet _ _ (by norm_num) (right_size i)]
    exact mul_zero (1/4:ℝ)
  lands := by
    rw [pow_zero,pow_zero,iterate_one,hmodel.fold _ _ (by norm_num) (by norm_num)]
    norm_num
  tangent := by
    rw [pow_zero,iterate_one,contactMap_fold]

/-- Perturb the fixed map on one ball centered at (4⁻ⁱ,0), for every
sufficiently large i. The resulting least periods run through every
sufficiently large integer. No assertion of coexistence is made. -/
theorem contactMap_closing :
    ∀ᶠ i : ℕ in atTop, ∃ (χ : ContDiffBump (((1/4:ℝ)^i),(0:ℝ)))
      (b : ℕ → Param Plane) (x : ℕ → Plane),
      Tendsto b atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 (((1/4:ℝ)^i),(0:ℝ))) ∧
      ∀ᶠ n in atTop, LocalSink univ (shift χ (b n) ∘ contactMap) (x n) ∧
        minimalPeriod (shift χ (b n) ∘ contactMap) (x n) = n+(i+1+i) := by
  let A := (1/4:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have ha : ‖A‖ ≤ 1/4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖(1/4:ℝ) • v‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  refine contactTails.closes (A := A) (γ := 2)
    (contact_smooth (n := 1)) (contact_inverse_smooth (n := 1))
    (contact_smooth (n := 2)).contDiffAt ?_ ?_ ?_ (by norm_num) ?_
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 3/4)] with y hy
    rw [hmodel.linear _ _ (by norm_num) (by simpa using hy)]
    exact mul_zero _
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 5/4)] with x hx
    rw [hmodel.linear _ _ (by simpa using hx) (by norm_num)]
    exact mul_zero _
  · intro v
    rw [hmodel.derivative.fderiv]
    rfl
  · norm_num
    linarith

end QuadraticBirth


namespace QuadraticBirth

def contactDiffeo (r : ℕ) : CrDiffeo r Plane where
  homeo := contactMap
  regular := contact_smooth (n := r)
  inverse_regular := contact_inverse_smooth (n := r)

/-- Every Cʳ neighborhood of the explicit four-shear map contains
a nonempty open set realizing each prescribed sufficiently large
least period. The open set can depend on the period. -/
theorem contact_open_windows {r : ℕ} (hr : 1 ≤ r)
    (U : Set (CrDiffeo r Plane)) (hU : U ∈ 𝓝 (contactDiffeo r)) :
    ∀ᶠ m : ℕ in atTop, ∃ V : Set (CrDiffeo r Plane), IsOpen V ∧ V.Nonempty ∧
      V ⊆ U ∧ ∀ g ∈ V, m ∈ sinkPeriods univ g := by
  obtain ⟨i,χ,b,x,hb,_,hs⟩ := contactMap_closing.exists
  obtain ⟨W,hW,hopen,hmem⟩ := mem_nhds_iff.mp hU
  have hp := hb.eventually (CrDiffeo.eventually_mem_perturb χ (contactDiffeo r)
    (hopen.mem_nhds hmem))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.and hs)
  filter_upwards [eventually_ge_atTop (N+(i+1+i))] with m hm
  let n := m-(i+1+i)
  obtain ⟨⟨G,hG,he⟩,hS,hP⟩ := hN n (by unfold n; omega)
  have hper : m ∈ sinkPeriods univ G := by
    rw [he]
    exact ⟨x n,hS,hP.trans (Nat.sub_add_cancel (by omega))⟩
  let V := {g : CrDiffeo r Plane | m ∈ sinkPeriods univ g}
  have hv : IsOpen V := (CrDiffeo.stateC1 hr).isOpen_sinkPeriod isOpen_univ m
  exact ⟨W ∩ V,hopen.inter hv,⟨G,hG,hper⟩,inter_subset_left.trans hW,fun _ h => h.2⟩

end QuadraticBirth

