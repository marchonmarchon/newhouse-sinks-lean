import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

/-! A differentiability bridge for a parameter-dependent contraction.
The derivative is solved by a second contraction, not postulated.
For sequence-space graph transforms, Fréchet differentiability of the
superposition operator (including uniformity over symbols) remains a
separate hypothesis to be proved. -/
namespace SmoothFixedPoint
open Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A residual bound for an approximate fixed point. -/
theorem residual_bound (T : E → E) (k : NNReal) (hk : k < 1)
    (hT : LipschitzWith k T) (z w : E) (hz : T z = z) :
    (1-(k : ℝ))*‖z-w‖ ≤ ‖T w-w‖ := by
  have h := hT.dist_le_mul z w
  rw [hz, dist_eq_norm, dist_eq_norm] at h
  have ht : ‖z-w‖ ≤ ‖z-T w‖+‖T w-w‖ := by
    rw [← show z-T w+(T w-w) = z-w by abel]
    exact norm_add_le _ _
  linarith

/-- The tangent equation v = L(1,v) has a unique solution if the
state-coordinate part of the derivative is a strict contraction. -/
theorem tangent_exists (L : (ℝ × E) →L[ℝ] E) (k : NNReal) (hk : k < 1)
    (hL : ∀ v : E, ‖L (0,v)‖ ≤ (k:ℝ)*‖v‖) :
    ∃! v : E, L (1,v) = v := by
  let T : E → E := fun v => L (1,v)
  have hc : ContractingWith k T := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (L (1,v)) (L (1,w)) ≤ _
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hpair : ((1:ℝ),v)-((1:ℝ),w) = (0,v-w) := by
      ext <;> simp
    rw [hpair]
    exact hL (v-w)
  exact ⟨ContractingWith.fixedPoint T hc, hc.fixedPoint_isFixedPt,
    fun v hv => hc.fixedPoint_unique hv⟩

/-- Bound the size of the tangent response to the parameter forcing. -/
theorem tangent_bound (L : (ℝ × E) →L[ℝ] E) (k : NNReal)
    (hL : ∀ v : E, ‖L (0,v)‖ ≤ (k:ℝ)*‖v‖)
    (v : E) (hv : L (1,v) = v) :
    (1-(k:ℝ))*‖v‖ ≤ ‖L (1,0)‖ := by
  have he : ((1:ℝ),v) = (1,0)+(0,v) := by ext <;> simp
  have h : ‖v‖ ≤ ‖L (1,0)‖+(k:ℝ)*‖v‖ := by
    calc
      ‖v‖ = ‖L (1,v)‖ := by rw [hv]
      _ = ‖L (1,0)+L (0,v)‖ := by rw [he,map_add]
      _ ≤ ‖L (1,0)‖+‖L (0,v)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (hL v) _
  linarith

/-- A first-order approximate fixed point with o(|t-p|) residual gives
an exact differentiable fixed-point curve. No assumed continuity of the
exact fixed point is needed. -/
theorem derivative_of_trial (T : ℝ → E → E) (z : ℝ → E)
    (k : NNReal) (hk : k < 1) (hT : ∀ t, LipschitzWith k (T t))
    (hz : ∀ t, T t (z t) = z t) (p : ℝ) (v : E)
    (htrial : HasDerivAt (fun t => T t (z p+(t-p) • v)) v p) :
    HasDerivAt z v p := by
  have hk' : 0 < 1-(k:ℝ) := by
    have h : (k:ℝ) < 1 := by exact_mod_cast hk
    linarith
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := (Asymptotics.isLittleO_iff.mp htrial.isLittleO)
    (mul_pos hk' hε)
  filter_upwards [he] with t ht
  have hbase : T p (z p+(p-p) • v) = z p := by simp [hz p]
  change ‖T t (z p+(t-p) • v)-T p (z p+(p-p) • v)-(t-p) • v‖ ≤
    (1-(k:ℝ))*ε*‖t-p‖ at ht
  rw [hbase] at ht
  let w := z p+(t-p) • v
  have hr := residual_bound (T t) k hk (hT t) (z t) w (hz t)
  have h₁ : z t-w = z t-z p-(t-p) • v := by dsimp [w]; abel
  have h₂ : T t w-w = T t (z p+(t-p) • v)-z p-(t-p) • v := by
    dsimp [w]; abel
  rw [h₁,h₂] at hr
  have hh := hr.trans ht
  apply (mul_le_mul_iff_right₀ hk').mp
  calc
    _ ≤ (1-(k:ℝ))*ε*‖t-p‖ := hh
    _ = (1-(k:ℝ))*(ε*‖t-p‖) := by ring

/-- Differentiate the fixed-point curve using the actual joint derivative
of the operator. The tangent vector is constructed by Banach's theorem. -/
theorem differentiable_fixed_point (F : ℝ × E → E) (z : ℝ → E)
    (k : NNReal) (hk : k < 1)
    (hT : ∀ t, LipschitzWith k (fun x => F (t,x)))
    (hz : ∀ t, F (t,z t) = z t) (p : ℝ)
    (L : (ℝ × E) →L[ℝ] E) (hF : HasFDerivAt F L (p,z p))
    (hL : ∀ v : E, ‖L (0,v)‖ ≤ (k:ℝ)*‖v‖) :
    ∃ v : E, HasDerivAt z v p ∧ L (1,v) = v ∧
      (1-(k:ℝ))*‖v‖ ≤ ‖L (1,0)‖ := by
  obtain ⟨v,hv,_⟩ := tangent_exists L k hk hL
  refine ⟨v,?_,hv,tangent_bound L k hL v hv⟩
  let γ : ℝ → ℝ × E := fun t => (p,z p)+(t-p) • (1,v)
  have hγ : HasDerivAt γ (1,v) p := by
    have h := (((hasDerivAt_id p).sub_const p).smul_const ((1:ℝ),v)).const_add (p,z p)
    simpa [γ] using h
  have hγp : γ p = (p,z p) := by simp [γ]
  have hF' : HasFDerivAt F L (γ p) := by rw [hγp]; exact hF
  have hcomp := hF'.comp_hasDerivAt p hγ
  rw [hv] at hcomp
  apply derivative_of_trial (fun t x => F (t,x)) z k hk hT hz p v
  have he : F ∘ γ = fun t : ℝ => F (t,z p+(t-p) • v) := by
    funext t
    change F ((p,z p)+(t-p) • ((1:ℝ),v)) = _
    apply congrArg F
    apply Prod.ext
    · change p+(t-p)*1 = t
      ring
    · rfl
  rwa [he] at hcomp

end SmoothFixedPoint
