import ClassicalNewhouse1996
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Sink birth in a two-strip quadratic unfolding

A concrete planar family with an exactly linear saddle and a one-step
quadratic transition. We derive the return, contraction, localization,
first-return test and open parameter windows from the two branch formulas.
The Jacobian determinants of the two branches are l*g and -c/4.
For matching orientation choose c with sign opposite to l*g. Global
invertibility is neither assumed nor implied. No density of tangencies or coexistence is inferred
from the single unfolding.
-/

noncomputable section
open Function Filter Topology Set ClassicalNewhouse1996
namespace QuadraticBirth

abbrev Plane := ℝ × ℝ

/-- Local linear branch and global fold. Their source strips are disjoint. -/
structure Model (f : Plane → Plane) (l g c μ : ℝ) : Prop where
  linear : ∀ x y : ℝ, |x| ≤ 5/4 → |y| ≤ 3/4 → f (x,y) = (l*x,g*y)
  fold : ∀ x y : ℝ, |x| ≤ 3/4 → |y-1| ≤ 1/8 → f (x,y) = (1+(y-1)/4, μ+c*x-(y-1)^2)

/-- A concrete total extension, exhibiting consistency of the two branches.
The theorem also applies to smooth extensions satisfying the same formulas. -/
def exampleFamily (l g c μ : ℝ) (p : Plane) : Plane :=
  if |p.2| ≤ 3/4 then (l*p.1,g*p.2) else (1+(p.2-1)/4, μ+c*p.1-(p.2-1)^2)

theorem example_model (l g c μ : ℝ) : Model (exampleFamily l g c μ) l g c μ where
  linear x y _ hy := if_pos hy
  fold x y _ hy := if_neg (by
    change ¬ |y| ≤ 3/4
    linarith [(abs_le.mp hy).1, le_abs_self y])

def box : Set Plane := {p | |p.1| ≤ 5/4 ∧ |p.2| ≤ 5/4}

def entry (t : ℝ) (z : Plane) : Plane := (1+t*z.1,t*(1+t*z.2))
def modelReturn (M q : ℝ) (z : Plane) : Plane := (z.2/4,M-z.2^2+q*z.1)

private def axis (t : ℝ) (ht : t ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := x/t
  invFun x := t*x
  left_inv x := mul_div_cancel₀ x ht
  right_inv x := mul_div_cancel_left₀ x ht
  map_add' x y := add_div _ _ _
  map_smul' c x := by simp [mul_div_assoc]
  continuous_toFun := continuous_id.div_const _
  continuous_invFun := continuous_const.mul continuous_id

private def chart (t : ℝ) (ht : t ≠ 0) : Plane ≃L[ℝ] Plane :=
  (axis t ht).prodCongr (axis (t^2) (pow_ne_zero _ ht))

private theorem chart_entry (t : ℝ) (ht : t ≠ 0) (z : Plane) :
    ((1,t) : Plane) + (chart t ht).symm z = entry t z := by
  apply Prod.ext
  · rfl
  · change t + t^2*z.2 = t*(1+t*z.2)
    ring

private theorem normalized_birth (M q : ℝ) (hM : |M| ≤ 1/64) (hq : |q| ≤ 1/4) :
    ∃ z : Plane, ‖z‖ ≤ 1/16 ∧ modelReturn M q z = z ∧
      ∃ L : Plane →L[ℝ] Plane, HasFDerivAt (modelReturn M q) L z ∧ ‖L‖ ≤ 1/2 := by
  have he (z : Plane) : modelReturn M q z - parabola (1/4:ℝ) M z = (0,q*z.1) := by
    apply Prod.ext <;> simp [modelReturn,parabola]; ring
  have hb (z : Plane) : ‖((0,q*z.1) : Plane)‖ ≤ (1/4:ℝ)*‖z‖ := by
    have hx : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
    rw [Prod.norm_def]
    apply max_le
    · change ‖(0:ℝ)‖ ≤ _
      rw [norm_zero]
      positivity
    · change ‖q*z.1‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hq hx (abs_nonneg _) (by norm_num)
  refine perturbed_parabola_sink (1/4:ℝ) M _ (by norm_num) hM ?_ ?_ ?_
  · intro z hz
    rw [he]
    dsimp [radius] at hz
    linarith [hb z]
  · intro z w _ _
    rw [he, he]
    have hi : ((0,q*z.1) : Plane) - (0,q*w.1) = (0,q*(z-w).1) := by
      apply Prod.ext <;> simp [mul_sub]
    rw [hi]
    exact hb _
  · intro z _
    unfold modelReturn
    simp only [pow_two,div_eq_mul_inv]
    fun_prop

private theorem small_stable {l g : ℝ} (hg : 2 ≤ |g|) (hlg : |l*g| < 1) :
    |l| < 1/2 := by
  rw [abs_mul] at hlg
  nlinarith [mul_le_mul_of_nonneg_left hg (abs_nonneg l)]

private theorem small_scale {g : ℝ} (hg : 2 ≤ |g|) {j k : ℕ} (hj : j < k) :
    |g^j * (g^k)⁻¹| ≤ 1/2 := by
  have hg0 : 0 < |g| := by linarith
  rw [abs_mul, abs_inv, abs_pow, abs_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hg0 k)]
  have he : |g|^j * 2 ≤ |g|^k := calc
    _ ≤ |g|^j * |g| := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = |g|^(j+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hj
  linarith

/-- A point on the forward stable set and a point on the backward unstable
set, in a common horizontal chart near the homoclinic contact. -/
def stableArc (a : ℝ) : Plane := (1+a/4,0)
def unstableArc (μ a : ℝ) : Plane := (1+a/4, μ-a^2)

def HasBackwardOrbit (f : Plane → Plane) (p : Plane) : Prop :=
  ∃ b : ℕ → Plane, f (b 0) = p ∧ (∀ j, f (b (j+1)) = b j) ∧
    Tendsto b atTop (𝓝 0)

/-- The two arcs are dynamically realized. In particular this is a genuine
homoclinic contact at μ = 0, with the two exact graph heights 0 and μ - a².
The global map need not be invertible to witness the backward branch. -/
theorem contact_arcs {f : Plane → Plane} {l g c μ : ℝ}
    (H : Model f l g c μ) (hg : 2 ≤ |g|) (hlg : |l*g| < 1)
    (a : ℝ) (ha : |a| ≤ 1/8) :
    f 0 = 0 ∧ Tendsto (fun j : ℕ => f^[j] (stableArc a)) atTop (𝓝 0) ∧
      HasBackwardOrbit f (unstableArc μ a) ∧
      unstableArc μ a - stableArc a = (0, μ-a^2) := by
  have hg0 : g ≠ 0 := abs_pos.mp (by linarith)
  have hl : |l| < 1 := by linarith [small_stable hg hlg]
  have hgi : |g⁻¹| < 1 := by
    rw [abs_inv,inv_eq_one_div,div_lt_iff₀ (abs_pos.mpr hg0)]
    linarith
  have hxa : |1+a/4| ≤ 5/4 := by
    have hh := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hya : |1+a| ≤ 5/4 := by
    have hh := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hforward (j : ℕ) : f^[j] (stableArc a) = (l^j*(1+a/4),0) := by
    induction j with
    | zero => simp [stableArc]
    | succ j ih =>
      have hj : |l^j*(1+a/4)| ≤ 5/4 := by
        rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hl.le)).trans hxa
      rw [iterate_succ_apply',ih,H.linear _ _ hj (by norm_num),pow_succ',mul_assoc,mul_zero]
  let b : ℕ → Plane := fun j => (0,(g⁻¹)^j*(1+a))
  have hb (j : ℕ) : f (b (j+1)) = b j := by
    have hsmall : |(g⁻¹)^(j+1)| ≤ 1/2 := by
      simpa only [pow_zero,one_mul,inv_pow] using small_scale hg (Nat.succ_pos j)
    have hh : |(g⁻¹)^(j+1)*(1+a)| ≤ 3/4 := by
      rw [abs_mul]
      exact (mul_le_mul hsmall hya (abs_nonneg _) (by norm_num)).trans (by norm_num)
    dsimp [b]
    rw [H.linear _ _ (by norm_num) hh,mul_zero,pow_succ',mul_assoc,mul_inv_cancel_left₀ hg0]
  refine ⟨?_,?_,⟨b,?_,hb,?_⟩,?_⟩
  · change f (0,0) = (0,0)
    rw [H.linear _ _ (by norm_num) (by norm_num),mul_zero,mul_zero]
  · simp only [hforward]
    have hlim : Tendsto (fun j : ℕ => l^j*(1+a/4)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl).mul_const (1+a/4)
    exact hlim.prodMk_nhds tendsto_const_nhds
  · have hy : |1+a-1| ≤ 1/8 := by simpa using ha
    simpa [b,unstableArc] using H.fold 0 (1+a) (by norm_num) hy
  · have hlim : Tendsto (fun j : ℕ => (g⁻¹)^j*(1+a)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hgi).mul_const (1+a)
    exact tendsto_const_nhds.prodMk_nhds hlim
  · apply Prod.ext <;> simp [stableArc,unstableArc]

/-- The nonzero homoclinic point at the tangency. -/
theorem homoclinic {f : Plane → Plane} {l g c : ℝ}
    (H : Model f l g c 0) (hg : 2 ≤ |g|) (hlg : |l*g| < 1) :
    f 0 = 0 ∧ ((1,0) : Plane) ≠ 0 ∧
    Tendsto (fun j : ℕ => f^[j] (1,0)) atTop (𝓝 0) ∧ HasBackwardOrbit f (1,0) := by
  obtain ⟨hfix,hf,hb,_⟩ := contact_arcs H hg hlg 0 (by norm_num)
  refine ⟨hfix,?_,?_,?_⟩
  · intro hp
    have hh := congrArg Prod.fst hp
    norm_num at hh
  · simpa [stableArc] using hf
  · simpa [unstableArc] using hb

/-- The entire input ball follows the specified branch for exactly k steps.
Only the formula for the map on each of the two strips is used. -/
theorem itinerary {f : Plane → Plane} {l g c μ : ℝ}
    (H : Model f l g c μ) (hg : 2 ≤ |g|) (hlg : |l*g| < 1)
    (k : ℕ) (hk : 0 < k) (z : Plane) (hz : ‖z‖ ≤ radius) :
    let t := (g^k)⁻¹
    let p := entry t z
    (∀ j ≤ k, f^[j] p ∈ box) ∧
    (3/4 < |p.1|) ∧
    (∀ j, 0 < j → j ≤ k → |(f^[j] p).1| ≤ 3/4) ∧
    f^[k+1] p = (1+t*z.2/4,μ+c*l^k*(1+t*z.1)-(t*z.2)^2) := by
  let t := (g^k)⁻¹
  let x := 1+t*z.1
  let y := 1+t*z.2
  have hl := small_stable hg hlg
  have hg0 : g ≠ 0 := abs_pos.mp (by linarith)
  have ht : |t| ≤ 1/2 := by simpa [t] using small_scale hg hk
  have hz' : |z.1| ≤ 1/8 ∧ |z.2| ≤ 1/8 := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,radius] using hz
  have hscale (a : ℝ) (ha : |a| ≤ 1/8) : |t*a| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_mul ht ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hx : 3/4 < |x| ∧ |x| ≤ 5/4 := by
    have hh := abs_le.mp (hscale _ hz'.1)
    dsimp [x]
    exact ⟨by linarith [le_abs_self (1+t*z.1)],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hy : |y| ≤ 5/4 := by
    have hh := abs_le.mp (hscale _ hz'.2)
    dsimp [y]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hstable (j : ℕ) : |l^j*x| ≤ 5/4 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg l)
      (by linarith : |l| ≤ 1))).trans hx.2
  have hsep (j : ℕ) (hj : 0 < j) : |l^j*x| ≤ 3/4 := by
    cases j with
    | zero => omega
    | succ i =>
      rw [pow_succ',mul_assoc,abs_mul]
      exact (mul_le_mul hl.le (hstable i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpre (j : ℕ) (hj : j < k) : |g^j*(t*y)| ≤ 3/4 := by
    rw [← mul_assoc, abs_mul]
    exact (mul_le_mul (small_scale hg hj) hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hexit : g^k*(t*y) = y := mul_inv_cancel_left₀ (pow_ne_zero _ hg0) y
  have hpath (j : ℕ) (hj : j ≤ k) :
      f^[j] (entry t z) = (l^j*x,g^j*(t*y)) := by
    induction j with
    | zero => simp [entry,x,y]
    | succ i ih =>
      rw [iterate_succ_apply',ih (by omega),H.linear _ _ (hstable i) (hpre i hj)]
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
  refine ⟨?_,hx.1,?_,?_⟩
  · intro j hj
    rw [hpath j hj]
    refine ⟨hstable j,?_⟩
    change |g^j*(t*y)| ≤ 5/4
    rcases hj.eq_or_lt with h | h
    · rw [h,hexit]; exact hy
    · exact (hpre j h).trans (by norm_num)
  · intro j hj hj'
    rw [hpath j hj']
    exact hsep j hj
  · rw [iterate_succ_apply', hpath k le_rfl, hexit, H.fold _ _ (hsep k hk)
      (by simpa [y] using hscale _ hz'.2)]
    simp [x,y,t,mul_assoc]

/-- Realize the normalized return on the complete ball, with an actual
invertible linear chart. -/
private theorem return_identity {f : Plane → Plane} {l g c μ M : ℝ}
    (H : Model f l g c μ) (hg : 2 ≤ |g|) (hlg : |l*g| < 1)
    (k : ℕ) (hk : 0 < k) (ht : (g^k)⁻¹ ≠ 0)
    (hμ : μ = (g^k)⁻¹ - c*l^k + ((g^k)⁻¹)^2 * M)
    (z : Plane) (hz : ‖z‖ ≤ radius) :
    chartReturn f (k+1) (chart (g^k)⁻¹ ht) (1,(g^k)⁻¹) z =
      modelReturn M (c*(l*g)^k) z := by
  let t := (g^k)⁻¹
  have h := (itinerary H hg hlg k hk z hz).2.2.2
  have hq : t * (l*g)^k = l^k := by
    rw [mul_pow, mul_comm]
    exact mul_inv_cancel_right₀ (pow_ne_zero _ (show g ≠ 0 from abs_pos.mp (by linarith))) _
  have hi : f^[k+1] (entry t z) = entry t (modelReturn M (c*(l*g)^k) z) := by
    rw [h]
    apply Prod.ext
    · change 1+t*z.2/4 = 1+t*(z.2/4)
      ring
    · change μ+c*l^k*(1+t*z.1)-(t*z.2)^2 = t*(1+t*(M-z.2^2+c*(l*g)^k*z.1))
      change μ = t - c*l^k + t^2*M at hμ
      rw [hμ]
      linear_combination -c*t*z.1 * hq
  rw [chartReturn,chart_entry,hi,← chart_entry _ ht,add_sub_cancel_left,
    ContinuousLinearEquiv.apply_symm_apply]

/-- An explicit birth band for each admissible return time. -/
theorem sink_at_scale {f : Plane → Plane} {l g c μ M : ℝ}
    (H : Model f l g c μ) (hg : 2 ≤ |g|) (hlg : |l*g| < 1)
    (k : ℕ) (hk : 0 < k) (hq : |c*(l*g)^k| ≤ 1/4)
    (hM : |M| ≤ 1/64) (hμ : μ = (g^k)⁻¹ - c*l^k + ((g^k)⁻¹)^2 * M) :
    k+1 ∈ sinkPeriods box f := by
  have hg0 : g ≠ 0 := abs_pos.mp (by linarith)
  have ht : (g^k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hg0)
  let e := chart (g^k)⁻¹ ht
  let o : Plane := (1,(g^k)⁻¹)
  obtain ⟨z,hz,hfix,L,hL,hsmall⟩ := normalized_birth M _ hM hq
  have hz' : ‖z‖ < radius := by dsimp [radius]; linarith
  have heq := return_identity H hg hlg k hk ht hμ
  have hfix' : chartReturn f (k+1) e o z = z := (heq z hz'.le).trans hfix
  have hevent : chartReturn f (k+1) e o =ᶠ[𝓝 z] modelReturn M (c*(l*g)^k) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz')] with w hw
    exact heq w (le_of_lt hw)
  have hp := chart_fixed_is_periodic f _ e o z hfix'
  let p := o + e.symm z
  have hdata : (∀ j ≤ k, f^[j] p ∈ box) ∧ 3/4 < |p.1| ∧
      (∀ j, 0 < j → j ≤ k → |(f^[j] p).1| ≤ 3/4) := by
    have he : p = entry (g^k)⁻¹ z := chart_entry _ ht _
    rw [he]
    have h := itinerary H hg hlg k hk z hz'.le
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hloc : orbitSet f p ⊆ box := by
    rintro _ ⟨j,rfl⟩
    change f^[j] p ∈ box
    have hpp : IsPeriodicPt f (k+1) p := hp
    rw [← hpp.iterate_mod_apply j]
    exact hdata.1 _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos k)))
  have hleast : minimalPeriod f p = k+1 := by
    apply least_period_from_first_return f p _ (Nat.succ_pos k) hp {w | 3/4 < |w.1|} hdata.2.1
    intro j hj hjk
    exact not_lt.mpr (hdata.2.2 j hj (Nat.le_of_lt_succ hjk))
  exact ⟨p,⟨hloc,k+1,e,o,z,L,Nat.succ_pos k,rfl,hp,hL.congr_of_eventuallyEq hevent,
    hsmall.trans_lt (by norm_num)⟩,hleast⟩

/-- Arbitrarily close to the tangency parameter, every sufficiently long
least period occurs on a nonempty open interval. The window may depend on k. -/
theorem birth_windows (F : ℝ → Plane → Plane) (l g c : ℝ)
    (hg : 2 ≤ |g|) (hlg : |l*g| < 1)
    (hF : ∀ᶠ μ in 𝓝 (0:ℝ), Model (F μ) l g c μ) (V : Set ℝ) (hV : V ∈ 𝓝 (0:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ V ∧
      ∀ μ ∈ Ioo a b, k+1 ∈ sinkPeriods box (F μ) := by
  have hg0 : g ≠ 0 := abs_pos.mp (by linarith)
  have hgi : |g⁻¹| < 1 := by
    rw [abs_inv, inv_eq_one_div,div_lt_iff₀ (abs_pos.mpr hg0)]
    linarith
  have hl : |l| < 1 := by linarith [small_stable hg hlg]
  have hc : Tendsto (fun k : ℕ => (g^k)⁻¹-c*l^k) atTop (𝓝 0) := by
    simpa only [inv_pow,mul_zero,sub_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hgi).sub
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl).const_mul c)
  have hq : Tendsto (fun k : ℕ => |c*(l*g)^k|) atTop (𝓝 0) := by
    simpa only [mul_zero,abs_zero] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlg).const_mul c).abs
  have hs : {μ | Model (F μ) l g c μ} ∩ V ∈ 𝓝 (0:ℝ) := inter_mem hF hV
  filter_upwards [hc.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hs)),
    hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)), eventually_gt_atTop 0] with k hk hkq hk0
  let center := (g^k)⁻¹-c*l^k
  let d := ((g^k)⁻¹)^2
  have hd : 0 < d := sq_pos_of_ne_zero (inv_ne_zero (pow_ne_zero _ hg0))
  let W := interior ({μ | Model (F μ) l g c μ} ∩ V) ∩ Ioo (center-d/64) (center+d/64)
  have hcW : center ∈ W := ⟨hk,by constructor <;> linarith⟩
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.inter isOpen_Ioo).mem_nhds hcW)
  refine ⟨a,b,hab.1.trans hab.2,fun _ h => (interior_subset (hsub h).1).2,?_⟩
  intro μ hμ
  have hm : |(μ-center)/d| ≤ 1/64 := by
    have hw : μ ∈ Ioo (center-d/64) (center+d/64) := (hsub hμ).2
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  apply sink_at_scale (interior_subset (hsub hμ).1).1 hg hlg k hk0 (le_of_lt hkq) hm
  change μ = center+d*((μ-center)/d)
  rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel]

end QuadraticBirth

