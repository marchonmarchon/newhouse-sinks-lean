import CoupledGap
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Persistent contact of two curved laminations

We minimize the difference of the two graphs for each pair of labels.
The minimizing location need not be unique or vary continuously. Uniform
lower and upper secants between neighboring leaves pass to this minimum.
Only strict inequalities at three corner pairs need to be continued.
-/
noncomputable section
open NewhouseGap Set Filter Topology
namespace Newhouse

structure MovingGraphs (K J : Frame) (p q : ℝ) where
  U : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  a : ℝ
  A : ℝ
  b : ℝ
  B : ℝ
  ha : 0 < a
  hA : 0 < A
  hb : 0 < b
  hB : 0 < B
  order : b ≤ B
  span : p < q
  du : ∀ x ∈ K.carrier, ∀ r ∈ Icc p q, DifferentiableAt ℝ (U x) r
  ds : ∀ y ∈ J.carrier, ∀ r ∈ Icc p q, DifferentiableAt ℝ (S y) r
  usec : ∀ x ∈ K.carrier, ∀ z ∈ K.carrier, x ≤ z → ∀ r ∈ Icc p q,
    a * (z-x) ≤ U z r - U x r ∧ U z r - U x r ≤ A * (z-x)
  ssec : ∀ y ∈ J.carrier, ∀ w ∈ J.carrier, y ≤ w → ∀ r ∈ Icc p q,
    b * (w-y) ≤ S w r - S y r ∧ S w r - S y r ≤ B * (w-y)
  valley : ∀ x ∈ K.carrier, ∀ y ∈ J.carrier, ∃ r ∈ Icc p q,
    U x r - S y r < U x p - S y p ∧ U x r - S y r < U x q - S y q

namespace MovingGraphs
variable {K J : Frame} {p q : ℝ} (H : MovingGraphs K J p q)

def gap (x y t : ℝ) := H.U x t - H.S y t
def value (x y : ℝ) := sInf (H.gap x y '' Icc p q)

theorem minimum {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ J.carrier) :
    ∃ t ∈ Ioo p q, H.gap x y t = H.value x y ∧
      (∀ r ∈ Icc p q, H.value x y ≤ H.gap x y r) ∧
      deriv (H.U x) t = deriv (H.S y) t := by
  have hc : ContinuousOn (H.gap x y) (Icc p q) := fun t ht =>
    ((H.du x hx t ht).sub (H.ds y hy t ht)).continuousAt.continuousWithinAt
  have hk := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨t,ht,he⟩ := hk.sInf_mem ((nonempty_Icc.mpr H.span.le).image _)
  have hmin (r) (hr : r ∈ Icc p q) : H.value x y ≤ H.gap x y r :=
    csInf_le hk.bddBelow (mem_image_of_mem _ hr)
  obtain ⟨r,hr,hl,hu⟩ := H.valley x hx y hy
  have hm : H.gap x y t ≤ H.gap x y r := he.trans_le (hmin r hr)
  have hti : t ∈ Ioo p q := by
    change H.gap x y r < H.gap x y p at hl
    change H.gap x y r < H.gap x y q at hu
    exact ⟨ht.1.lt_of_ne (fun h => (hm.trans_lt hl).ne (congrArg (H.gap x y) h.symm)),
      ht.2.lt_of_ne (fun h => (hm.trans_lt hu).ne (congrArg (H.gap x y) h))⟩
  have hlocal : IsLocalMin (H.gap x y) t := by
    filter_upwards [Icc_mem_nhds hti.1 hti.2] with z hz
    exact he.trans_le (hmin z hz)
  exact ⟨t,hti,he,hmin,sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero
    ((H.du x hx t ht).hasDerivAt.sub (H.ds y hy t ht).hasDerivAt))⟩

def coupled : Coupled K J where
  D := H.value
  a := H.a
  A := H.A
  l := H.B⁻¹
  L := H.b⁻¹
  ha := H.ha
  hA := H.hA
  hl := inv_pos.mpr H.hB
  hL := inv_pos.mpr H.hb
  ordered := by simpa only [one_div] using one_div_le_one_div_of_le H.hb H.order
  first := by
    intro x hx z hz h y hy
    obtain ⟨u,hu,eu,mu,_⟩ := H.minimum hx hy
    obtain ⟨v,hv,ev,mv,_⟩ := H.minimum hz hy
    have hu' := Ioo_subset_Icc_self hu
    have hv' := Ioo_subset_Icc_self hv
    have ha := H.usec x hx z hz h v hv'
    have hb := H.usec x hx z hz h u hu'
    specialize mu v hv'
    specialize mv u hu'
    unfold gap at eu ev mu mv
    constructor <;> linarith
  second := by
    intro x hx y hy w hw h
    obtain ⟨u,hu,eu,mu,_⟩ := H.minimum hx hy
    obtain ⟨v,hv,ev,mv,_⟩ := H.minimum hx hw
    have hu' := Ioo_subset_Icc_self hu
    have hv' := Ioo_subset_Icc_self hv
    have ha := H.ssec y hy w hw h v hv'
    have hb := H.ssec y hy w hw h u hu'
    specialize mu v hv'
    specialize mv u hu'
    unfold gap at eu ev mu mv
    rw [inv_mul_le_iff₀ H.hB,le_inv_mul_iff₀ H.hb]
    constructor <;> linarith

/-- Both the contact point and the common tangent line are obtained. -/
def Touch : Prop :=
  ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, ∃ r ∈ Ioo p q,
    H.U x r = H.S y r ∧ deriv (H.U x) r = deriv (H.S y) r ∧
    ∀ z ∈ Icc p q, H.S y z ≤ H.U x z

def ratio := H.B⁻¹ * H.a / (H.b⁻¹ * H.A)

theorem touch (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hk : Thick K s) (hj : Thick J t) (margin : 1 ≤ (H.ratio*s)*t)
    (lo : H.value K.lo J.lo < 0) (mid : 0 < H.value K.hi J.lo)
    (hi : H.value K.hi J.hi < 0) : H.Touch := by
  obtain ⟨x,hx,y,hy,he⟩ := H.coupled.zero s t hs ht hk hj margin lo mid hi
  change H.value x y = 0 at he
  obtain ⟨r,hr,heq,hle,hd⟩ := H.minimum hx hy
  rw [he] at heq hle
  exact ⟨x,hx,y,hy,r,hr,sub_eq_zero.mp heq,hd,fun z hz => sub_nonneg.mp (hle z hz)⟩

variable {P : Type*} [TopologicalSpace P]

theorem value_continuous (G : P → MovingGraphs K J p q)
    {x y : ℝ} (hc : Continuous (fun z : P × ℝ => (G z.1).gap x y z.2)) :
    Continuous (fun d => (G d).value x y) :=
  isCompact_Icc.continuous_sInf (f := fun d => (G d).gap x y) hc

/-- The first contact need not have a unique critical point. A strict
margin at one parameter suffices with moving upper and lower bounds. -/
theorem persistent (G : P → MovingGraphs K J p q)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hk : Thick K s) (hj : Thick J t) (d : P)
    (margin : 1 < ((G d).ratio*s)*t)
    (lo : (G d).value K.lo J.lo < 0) (mid : 0 < (G d).value K.hi J.lo)
    (hi : (G d).value K.hi J.hi < 0)
    (hm : ContinuousAt (fun e => (G e).ratio) d)
    (hc : ∀ x ∈ K.carrier, ∀ y ∈ J.carrier,
      Continuous (fun z : P × ℝ => (G z.1).gap x y z.2)) :
    ∀ᶠ e in 𝓝 d, (G e).Touch := by
  have h₀ := ((hm.mul continuousAt_const).mul continuousAt_const).eventually (lt_mem_nhds margin)
  have h₁ := ((value_continuous G (hc _ K.lo_mem _ J.lo_mem)).tendsto d).eventually (gt_mem_nhds lo)
  have h₂ := ((value_continuous G (hc _ K.hi_mem _ J.lo_mem)).tendsto d).eventually (lt_mem_nhds mid)
  have h₃ := ((value_continuous G (hc _ K.hi_mem _ J.hi_mem)).tendsto d).eventually (gt_mem_nhds hi)
  filter_upwards [h₀,h₁,h₂,h₃] with e h hl hm' hh
  exact (G e).touch s t hs ht hk hj h.le hl hm' hh

end MovingGraphs
end Newhouse
