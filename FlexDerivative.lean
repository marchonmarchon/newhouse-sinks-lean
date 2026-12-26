import FlexLimit
import FlexCompare
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Difference quotients along a common itinerary

The secant field transports scaled orbit differences exactly. For one
fixed code the forward orbit depends nonexpansively on its initial base.
Hence every finite product applied to the initial difference quotient
stays in the unit ball. The individual matrices converge to the diagonal
secants as the two bases coalesce.
-/

noncomputable section
namespace LinkedHorseshoe.Flex
open Set Filter Topology Function QuadraticBirth CrossHorseshoe

def clip (x : ℝ) : I := by
  classical
  exact if h : x ∈ P then ⟨x,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem clip_val {x : ℝ} (h : x ∈ P) : (clip x).val = x := by
  classical
  simp [clip,h]

theorem clip_coe (a : I) : clip a.val = a := Subtype.ext (clip_val a.property)

theorem clip_near {a : I} (ha : a.val ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ y in 𝓝[≠] a.val, (clip y).val = y ∧ y ≠ a.val := by
  have hm : P ∈ 𝓝 a.val :=
    Icc_mem_nhds (by linarith [ha.1]) (by linarith [ha.2])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm,
    (self_mem_nhdsWithin : {a.val}ᶜ ∈ 𝓝[≠] a.val)] with y hy hne
  exact ⟨clip_val hy,hne⟩

def extend (C : System) (s : Code) (x : ℝ) := leaf C s (clip x)

theorem extend_coe (C : System) (s : Code) (a : I) : extend C s a.val = leaf C s a := by
  rw [extend,clip_coe]

namespace Field
variable {C : System} (D : Field C)

def twoBases (s : Code) (a b : I) : Path where
  A i := D.M (s i) (mixed C s b i) (mixed C s a i)
  ok _ := D.near _ _ _

private theorem nonexp (C : System) (s : Code) (a b : I) (i : ℕ) :
    dist (C.forwardCode s b i) (C.forwardCode s a i) ≤ dist b a := by
  simpa only [pow_zero,one_mul] using C.forward_decay s b a 0 i (Nat.zero_le i)

theorem converging_secants (s : Code) (a : I) (ha : a.val ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    Tendsto (fun y => (D.twoBases s a (clip y)).A i) (𝓝[≠] a.val)
      (𝓝 ((D.path s s a).A i)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [clip_near ha,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a.val hε)]
    with y hy hdist
  have hm : dist (mixed C s (clip y) i) (mixed C s a i) ≤ dist (clip y) a :=
    mixed_dist (nonexp C s a (clip y) i) (nonexp C s a (clip y) (i+1))
  have hδ : dist (clip y) a < ε := by
    change dist (clip y).val a.val < ε
    rw [hy.1]
    exact hdist
  rw [dist_eq_norm]
  refine (D.lip (s i) (mixed C s (clip y) i) (mixed C s a i)
    (mixed C s a i) (mixed C s a i)).trans_lt ?_
  rw [dist_self,max_eq_left dist_nonneg]
  linarith

theorem scaled_orbit (s : Code) (a b : I) (hne : b.val ≠ a.val) (i : ℕ) :
    (D.twoBases s a b).run (1,(leaf C s b-leaf C s a)/(b.val-a.val)) i =
      (b.val-a.val)⁻¹ • (pt (C.forwardCode s b i) - pt (C.forwardCode s a i)) := by
  induction i with
  | zero =>
    rw [Path.run]
    apply Prod.ext
    · simp only [pt,Prod.smul_fst,Prod.fst_sub,C.forward_initial,smul_eq_mul]
      exact (inv_mul_cancel₀ (sub_ne_zero.mpr hne)).symm
    · change (leaf C s b-leaf C s a)/(b.val-a.val) =
        (b.val-a.val)⁻¹*(leaf C s b-leaf C s a)
      exact div_eq_inv_mul _ _
  | succ i ih =>
    rw [Path.run,ih,map_smul,D.shift_step s s b a (i := i) rfl]
    rfl

theorem bounded_secants (s : Code) (a : I) (ha : a.val ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    ∀ᶠ y in 𝓝[≠] a.val, ‖(D.twoBases s a (clip y)).run
      (1,_root_.slope (extend C s) a.val y) i‖ ≤ 1 := by
  filter_upwards [clip_near ha] with y hy
  obtain ⟨he,hne⟩ := hy
  let b := clip y
  have hne' : b.val ≠ a.val := he.trans_ne hne
  have hs : _root_.slope (extend C s) a.val y =
      (leaf C s b-leaf C s a)/(b.val-a.val) := by
    rw [slope_def_field,extend_coe,show b.val = y from he]
    rfl
  rw [hs,D.scaled_orbit s a b hne' i,norm_smul,norm_inv,← dist_eq_norm (pt _) (pt _),pt_dist]
  have h : dist b a = ‖b.val-a.val‖ := dist_eq_norm b.val a.val
  exact (mul_le_mul_of_nonneg_left (nonexp C s a b i)
    (inv_nonneg.mpr (norm_nonneg _))).trans (by
      rw [h,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne'))])

/-- The limit of the leaf difference quotients is the slope with bounded
transport by every product of the diagonal secants. -/
theorem tangent (s : Code) (a : I) (ha : a.val ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (extend C s) a.val ∧
    (D.path s s a).Bounded (deriv (extend C s) a.val) := by
  obtain ⟨t,ht,hb⟩ := Path.converges
    (R := D.path s s a) (Q := fun y => D.twoBases s a (clip y))
    (u := _root_.slope (extend C s) a.val)
    (D.converging_secants s a ha) (D.bounded_secants s a ha)
  have hd : HasDerivAt (extend C s) t a.val := hasDerivAt_iff_tendsto_slope.mpr ht
  exact ⟨hd.differentiableAt,hd.deriv.symm ▸ hb⟩

include D in
theorem leaf_differentiable (s : Code) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (extend C s) x :=
  (D.tangent s ⟨x,by constructor <;> linarith [hx.1,hx.2]⟩ hx).1

end Field
end LinkedHorseshoe.Flex
