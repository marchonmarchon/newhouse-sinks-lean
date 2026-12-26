import SmoothFixedPoint
import UniformSequenceJets

/-! Twice differentiable fixed points of a uniform contraction. The
second derivative is the solution of a new affine contraction, rather
than a postulated differentiability of the fixed-point curve. -/
namespace SmoothFixedPoint
open Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The second tangent equation w = A w + forcing. -/
theorem acceleration_exists (L : (ℝ × E) →L[ℝ] E) (b : E)
    (k : NNReal) (hk : k < 1) (hL : ∀ v : E, ‖L (0,v)‖ ≤ (k:ℝ)*‖v‖) :
    ∃ w : E, L (0,w)+b = w ∧ (1-(k:ℝ))*‖w‖ ≤ ‖b‖ := by
  let T : E → E := fun w => L (0,w)+b
  have hT : ContractingWith k T := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (L (0,u)+b) (L (0,v)+b) ≤ _
    rw [dist_add_right,dist_eq_norm,dist_eq_norm,← map_sub]
    have hp : ((0:ℝ),u)-((0:ℝ),v) = (0,u-v) := by ext <;> simp
    rw [hp]
    exact hL _
  let w := ContractingWith.fixedPoint T hT
  have hw : L (0,w)+b = w := hT.fixedPoint_isFixedPt
  refine ⟨w,hw,?_⟩
  have hn : ‖w‖ ≤ (k:ℝ)*‖w‖+‖b‖ := calc
    ‖w‖ = ‖L (0,w)+b‖ := congrArg norm hw.symm
    _ ≤ ‖L (0,w)‖+‖b‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (hL w) _
  linarith

/-- Differentiate evaluation of a varying linear operator on the
linear trial tangent vector. This is the Banach-space product rule. -/
theorem derivative_operator_trial (L : ℝ → (ℝ × E) →L[ℝ] E)
    (p : ℝ) (K : (ℝ × E) →L[ℝ] E) (v w : E)
    (hK : HasDerivAt L K p) :
    HasDerivAt (fun t => L t (1,v+(t-p) • w))
      (L p (0,w)+K (1,v)) p := by
  let u : ℝ → ℝ × E := fun t => (1,v+(t-p) • w)
  have hu₀ : HasDerivAt (fun t : ℝ => v+(t-p) • w) w p := by
    simpa using ((((hasDerivAt_id p).sub_const p).smul_const w).const_add v)
  have hu : HasDerivAt u (0,w) p := (hasDerivAt_const p (1:ℝ)).prodMk hu₀
  have h := (hK.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt
  simpa [u] using h

/-- Second derivative of the fixed-point tangent curve, assuming the
joint Jacobian along the curve has derivative K at p. -/
theorem derivative_of_tangent_curve (L : ℝ → (ℝ × E) →L[ℝ] E)
    (v : ℝ → E) (k : NNReal) (hk : k < 1)
    (hL : ∀ t w, ‖L t (0,w)‖ ≤ (k:ℝ)*‖w‖)
    (hv : ∀ t, L t (1,v t) = v t)
    (p : ℝ) (K : (ℝ × E) →L[ℝ] E) (hK : HasDerivAt L K p) :
    ∃ w : E, HasDerivAt v w p ∧ L p (0,w)+K (1,v p) = w ∧
      (1-(k:ℝ))*‖w‖ ≤ ‖K (1,v p)‖ := by
  obtain ⟨w,hw,hbound⟩ := acceleration_exists (L p) (K (1,v p)) k hk (hL p)
  let T : ℝ → E → E := fun t z => L t (1,z)
  have hT : ∀ t, LipschitzWith k (T t) := by
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (L t (1,x)) (L t (1,y)) ≤ _
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    have hp : ((1:ℝ),x)-((1:ℝ),y) = (0,x-y) := by ext <;> simp
    rw [hp]
    exact hL t _
  have ht := derivative_operator_trial L p K (v p) w hK
  rw [hw] at ht
  exact ⟨w, derivative_of_trial T v k hk hT hv p w ht, hw,hbound⟩

/-- Apply the first and second tangent equations to a fixed-point curve.
The Jacobian derivative is obtained by differentiating the Jacobian
field in the actual tangent direction (1,v). -/
theorem twice_differentiable_fixed_point
    (F : ℝ × E → E) (z : ℝ → E) (L : (ℝ × E) → (ℝ × E) →L[ℝ] E)
    (k : NNReal) (hk : k < 1)
    (hT : ∀ t, LipschitzWith k (fun x => F (t,x)))
    (hz : ∀ t, F (t,z t) = z t)
    (hF : ∀ t, HasFDerivAt F (L (t,z t)) (t,z t))
    (hL : ∀ t w, ‖L (t,z t) (0,w)‖ ≤ (k:ℝ)*‖w‖)
    (p : ℝ) (B : (ℝ × E) →L[ℝ] ((ℝ × E) →L[ℝ] E))
    (hB : HasFDerivAt L B (p,z p)) :
    ∃ v : ℝ → E, ∃ w : E,
      (∀ t, HasDerivAt z (v t) t) ∧ HasDerivAt v w p ∧
      (1-(k:ℝ))*‖v p‖ ≤ ‖L (p,z p) (1,0)‖ ∧
      (1-(k:ℝ))*‖w‖ ≤ ‖B (1,v p) (1,v p)‖ := by
  have he : ∀ t, ∃ v : E, HasDerivAt z v t ∧
      L (t,z t) (1,v) = v ∧ (1-(k:ℝ))*‖v‖ ≤ ‖L (t,z t) (1,0)‖ := by
    intro t
    exact differentiable_fixed_point F z k hk hT hz t (L (t,z t)) (hF t) (hL t)
  choose v hv hve hvb using he
  let γ : ℝ → ℝ × E := fun t => (t,z t)
  have hγ : HasDerivAt γ (1,v p) p := (hasDerivAt_id p).prodMk (hv p)
  have hcomp : HasDerivAt (fun t => L (t,z t)) (B (1,v p)) p :=
    hB.comp_hasDerivAt p hγ
  obtain ⟨w,hw,_,hwb⟩ := derivative_of_tangent_curve
    (fun t => L (t,z t)) v k hk hL hve p (B (1,v p)) hcomp
  exact ⟨v,w,hv,hw,hvb p,hwb⟩

/-- Explicit bound on acceleration from a joint Hessian bound. -/
theorem acceleration_bound (k P H : ℝ) (hk : k < 1) (hP : 0 ≤ P)
    (hH : 0 ≤ H) (v w : E)
    (hv : (1-k)*‖v‖ ≤ P)
    (hw : (1-k)*‖w‖ ≤ H*(max 1 ‖v‖)^2) :
    ‖w‖ ≤ H*(max 1 (P/(1-k)))^2/(1-k) := by
  have hp : 0 < 1-k := by linarith
  have hv' : ‖v‖ ≤ P/(1-k) := (le_div_iff₀ hp).mpr (by nlinarith)
  have hm : max 1 ‖v‖ ≤ max 1 (P/(1-k)) := max_le_max le_rfl hv'
  have hsq : (max 1 ‖v‖)^2 ≤ (max 1 (P/(1-k)))^2 := by
    have ha : 0 ≤ max 1 ‖v‖ := le_trans (by norm_num) (le_max_left _ _)
    have hb : 0 ≤ max 1 (P/(1-k)) := ha.trans hm
    nlinarith
  apply (le_div_iff₀ hp).mpr
  calc
    ‖w‖*(1-k) = (1-k)*‖w‖ := mul_comm _ _
    _ ≤ H*(max 1 ‖v‖)^2 := hw
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hH

end SmoothFixedPoint

namespace UniformSequenceJets
open scoped Topology
open SmoothFixedPoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A genuine orbit-coordinate curve is twice differentiable as soon
as the sequence update and its Jacobian have the established jets.
This transfers sequence-space derivatives to any prescribed time index. -/
theorem smooth_orbit_coordinate
    (F : Domain V → Seq V) (z : ℝ → Seq V)
    (L : Domain V → Domain V →L[ℝ] Seq V)
    (k : NNReal) (hk : k < 1)
    (hT : ∀ t, LipschitzWith k (fun x => F (t,x)))
    (hz : ∀ t, F (t,z t) = z t)
    (hF : ∀ t, HasFDerivAt F (L (t,z t)) (t,z t))
    (hL : ∀ t w, ‖L (t,z t) (0,w)‖ ≤ (k:ℝ)*‖w‖)
    (p : ℝ) (B : Domain V →L[ℝ] (Domain V →L[ℝ] Seq V))
    (hB : HasFDerivAt L B (p,z p)) (i : ℕ) :
    ∃ v : ℝ → Seq V, ∃ w : Seq V,
      (∀ t, HasDerivAt (fun s => z s i) (v t i) t) ∧
      HasDerivAt (fun s => v s i) (w i) p ∧
      (1-(k:ℝ))*‖w i‖ ≤ ‖B (1,v p) (1,v p)‖ := by
  obtain ⟨v,w,hv,hw,_,hb⟩ := twice_differentiable_fixed_point F z L k hk hT hz hF hL p B hB
  refine ⟨v,w,?_,?_,?_⟩
  · intro t
    simpa using ((eval i).hasFDerivAt.comp_hasDerivAt t (hv t))
  · simpa using ((eval i).hasFDerivAt.comp_hasDerivAt p hw)
  · have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm w i)
      (by linarith : 0 ≤ 1-(k:ℝ))).trans hb

/-- End-to-end stencil version: uniform finite-dimensional jets imply
second differentiability of every orbit coordinate. This applies to
the one-sided cross-form update, once its local branches have been
extended or otherwise placed on a common Banach-space domain. -/
theorem smooth_orbit_from_stencils
    (F : Domain V → Seq V) (z : ℝ → Seq V)
    (f : ℕ → Stencil V → V)
    (hf : ∀ q i, F q i = f i (stencil i q))
    (D : ℕ → Stencil V → Stencil V →L[ℝ] V)
    (M C H : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hD : ∀ q i, ‖D i (stencil i q)‖ ≤ M)
    (k : NNReal) (hk : k < 1)
    (hT : ∀ t, LipschitzWith k (fun x => F (t,x)))
    (hz : ∀ t, F (t,z t) = z t)
    (hstate : ∀ t w i, ‖D i (stencil i (t,z t)) (stencil i (0,w))‖ ≤ (k:ℝ)*‖w‖)
    (hTaylor : ∀ p : ℝ, ∀ᶠ q in 𝓝 (p,z p), ∀ i,
      ‖f i (stencil i q)-f i (stencil i (p,z p))-
        D i (stencil i (p,z p)) (stencil i q-stencil i (p,z p))‖ ≤
        C*‖stencil i q-stencil i (p,z p)‖^2)
    (p : ℝ) (J : ℕ → Stencil V →L[ℝ] (Stencil V →L[ℝ] V))
    (hJ : ∀ i, ‖J i‖ ≤ H)
    (hTaylor₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (p,z p), ∀ i,
      ‖D i (stencil i q)-D i (stencil i (p,z p))-
        J i (stencil i q-stencil i (p,z p))‖ ≤ ε*‖stencil i q-stencil i (p,z p)‖)
    (i : ℕ) : ∃ v : ℝ → Seq V, ∃ w : Seq V,
      (∀ t, HasDerivAt (fun s => z s i) (v t i) t) ∧
      HasDerivAt (fun s => v s i) (w i) p ∧
      ‖w i‖ ≤ H*(max 1 (M/(1-(k:ℝ))))^2/(1-(k:ℝ)) := by
  let A : Domain V → ℕ → Domain V →L[ℝ] V :=
    fun q j => (D j (stencil j q)).comp (stencil j)
  have hA : ∀ q j x, ‖A q j x‖ ≤ M*‖x‖ := by
    intro q j x
    change ‖D j (stencil j q) (stencil j x)‖ ≤ _
    exact ((ContinuousLinearMap.le_opNorm (D j (stencil j q)) (stencil j x)).trans
      (mul_le_mul_of_nonneg_right (hD q j) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (stencil_bound j x) hM)
  let L : Domain V → Domain V →L[ℝ] Seq V := fun q => assemble (A q) M (hA q)
  have hcoord : ∀ q x j, L q x j = D j (stencil j q) (stencil j x) := by intro q x j; rfl
  have hF : ∀ t, HasFDerivAt F (L (t,z t)) (t,z t) := by
    intro t
    obtain ⟨L',hL',he⟩ := stencil_derivative F f hf (t,z t)
      (fun j => D j (stencil j (t,z t))) M C hM hC (hD (t,z t)) (hTaylor t)
    have hEq : L' = L (t,z t) := by
      apply ContinuousLinearMap.ext
      intro x
      ext j
      rw [he,hcoord]
    rwa [hEq] at hL'
  have hL : ∀ t w, ‖L (t,z t) (0,w)‖ ≤ (k:ℝ)*‖w‖ := by
    intro t w
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro j
    rw [hcoord]
    exact hstate t w j
  obtain ⟨B,hB,hBound⟩ := stencil_second_derivative L D hcoord (p,z p) J H hH hJ hTaylor₂
  obtain ⟨v,w,hv,hw,hvbound,hwbound⟩ := twice_differentiable_fixed_point
    F z L k hk hT hz hF hL p B hB
  refine ⟨v,w,?_,?_,?_⟩
  · intro t
    simpa using ((eval i).hasFDerivAt.comp_hasDerivAt t (hv t))
  · simpa using ((eval i).hasFDerivAt.comp_hasDerivAt p hw)
  · have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
    have hfbound : ‖L (p,z p) (1,0)‖ ≤ M := by
      have ht := assemble_bound (A (p,z p)) M (hA (p,z p)) ((1:ℝ), (0:Seq V))
      simpa [L, Prod.norm_def] using ht
    have hwb : (1-(k:ℝ))*‖w‖ ≤ H*(max 1 ‖v p‖)^2 := by
      refine hwbound.trans ((hBound (1,v p) (1,v p)).trans_eq ?_)
      simp [Prod.norm_def, pow_two, mul_assoc]
    exact (BoundedContinuousFunction.norm_coe_le_norm w i).trans
      (acceleration_bound (k:ℝ) M H hk' hM hH (v p) w (hvbound.trans hfbound) hwb)

end UniformSequenceJets

