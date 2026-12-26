import FlexPlaques
import CoupledGap
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Tangency of curved invariant plaques through a perturbed gate

For a pair of labels we follow one curved plaque through the physical
map. We compare the resulting height with the other curved plaque at
the actual output abscissa. Compactness gives a minimum over the gate.
Controlling this minimum in both labels allows use of the coupled gap
lemma, without prescribing a critical point or its dependence on labels.
-/

noncomputable section
namespace LinkedHorseshoe.Flex
open Set Function Filter Topology QuadraticBirth Newhouse CrossHorseshoe

namespace Plaques

variable {C : System} {ρ : ℝ} (A : Plaques C ρ)
theorem in_pad {x a : ℝ} (hx : x ∈ range A.L) (ha : a ∈ P) : A.Y x a ∈ P := by
  rw [show A.Y x a = _ from A.realize x hx ⟨a,ha⟩]
  exact (C.stableLeaf _ _).property

theorem lift_slope {x a b : ℝ} (hx : x ∈ range A.L) (ha : a ∈ P) (hb : b ∈ P) :
    |A.Y x a-A.Y x b| ≤ 1/5000*|a-b| := A.slope x hx ⟨a,ha⟩ ⟨b,hb⟩

theorem lift_secant {x y a : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range A.L)
    (hxy : x ≤ y) (ha : a ∈ P) :
    98/100*(y-x) ≤ A.Y y a-A.Y x a ∧ A.Y y a-A.Y x a ≤ 102/100*(y-x) :=
  A.secant x hx y hy hxy ⟨a,ha⟩

theorem offset {x a : ℝ} (hx : x ∈ range A.L) (ha : a ∈ J) :
    |A.Y x a-x| ≤ 1/10000 := by
  have hp : a ∈ P := by constructor <;> linarith [ha.1,ha.2]
  have h := A.lift_slope hx hp (show (1/2:ℝ) ∈ P by constructor <;> norm_num)
  rw [A.normalize x hx] at h
  have he : |a-1/2| ≤ 1/2 := by apply abs_le.mpr; constructor <;> linarith [ha.1,ha.2]
  linarith
end Plaques

namespace Contact

abbrev W := Icc (45/100:ℝ) (55/100)
abbrev V := Ioo (1/3+1/100:ℝ) (2/3-1/100)
theorem mid : (1/2:ℝ) ∈ W := by constructor <;> norm_num
theorem toJ {v : ℝ} (hv : v ∈ W) : v ∈ J := by constructor <;> linarith [hv.1,hv.2]
theorem toP {v : ℝ} (hv : v ∈ W) : v ∈ P := by constructor <;> linarith [hv.1,hv.2]
theorem toV {v : ℝ} (hv : v ∈ W) : v ∈ V := by constructor <;> linarith [hv.1,hv.2]

variable {r : ℕ} {F : CrDiffeo r Plane}
  (G : Good F) (A : Plaques G.C.dual (1/3)) (B : Plaques G.C (2/5))

def out (x v : ℝ) : Plane := F (A.Y x v,v)
def gap (x y v : ℝ) := (out G A x v).2 - B.Y y (out G A x v).1
def value (x y : ℝ) := sInf (gap G A B x y '' W)

theorem inside {x v : ℝ} (hx : x ∈ range A.L) (hv : v ∈ W) :
    (A.Y x v,v) ∈ gateBox := ⟨A.in_pad hx (toP hv),hv⟩

theorem output {x v : ℝ} (hx : x ∈ range A.L) (hv : v ∈ W) :
    (out G A x v).1 ∈ W := by
  have h := G.gate0 _ (inside G A hx hv)
  have h₁ := (norm_fst_le _).trans h
  rw [Real.norm_eq_abs] at h₁
  change |(out G A x v).1-(1/2-5/6*(v-1/2))| ≤ 1/100000 at h₁
  have hb := abs_le.mp h₁
  constructor <;> linarith [hv.1,hv.2]

theorem approximation {x y v : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L) (hv : v ∈ W) :
    |gap G A B x y v - (x-y-1/2+(5/6*(v-1/2))^2)| ≤ 1/1000/2 := by
  have h := G.gate0 _ (inside G A hx hv)
  have h₂ := (norm_snd_le _).trans h
  rw [Real.norm_eq_abs] at h₂
  change |(out G A x v).2-(A.Y x v-1/2+(5/6*(v-1/2))^2)| ≤ 1/100000 at h₂
  have h₃ := abs_le.mp h₂
  have h₄ := abs_le.mp (A.offset hx (toJ hv))
  have h₅ := abs_le.mp (B.offset hy (toJ (output G A hx hv)))
  unfold gap
  apply abs_le.mpr
  constructor <;> linarith

variable (hr : 1 ≤ r)
include hr

theorem derivative {x y v : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L) (hv : v ∈ W) :
    let u := fderiv ℝ (⇑F) (A.Y x v,v) (deriv (A.Y x) v,1)
    HasDerivAt (gap G A B x y)
      (u.2 - deriv (B.Y y) (out G A x v).1*u.1) v := by
  have hin : HasDerivAt (fun t => (A.Y x t,t)) (deriv (A.Y x) v,1) v :=
    (A.deriv x hx v (toJ hv)).hasDerivAt.prodMk (hasDerivAt_id' v)
  have hf := ((CrDiffeo.stateC1 (show 1 ≤ r by omega)).diff F (A.Y x v,v)).hasFDerivAt
  have h₁ := hf.fst.comp_hasDerivAt_of_eq v hin rfl
  have h₂ := hf.snd.comp_hasDerivAt_of_eq v hin rfl
  have h₃ := (B.deriv y hy _ (toJ (output G A hx hv))).hasDerivAt
  exact h₂.sub (h₃.comp_of_eq v h₁ rfl)

include G in
theorem residual {p q : Plane} (hp : p ∈ gateBox) (hq : q ∈ gateBox) :
    ‖(F q - gateModel q) - (F p - gateModel p)‖ ≤ 1/100000 * ‖q-p‖ := by
  have hconv : Convex ℝ gateBox := (convex_Icc _ _).prod (convex_Icc _ _)
  have hF : Differentiable ℝ (⇑F) := (CrDiffeo.stateC1 (show 1 ≤ r by omega)).diff F
  have hM : Differentiable ℝ gateModel := by unfold gateModel; fun_prop
  apply hconv.norm_image_sub_le_of_norm_fderiv_le
    (f := ⇑F - gateModel) (fun z _ => (hF z).sub (hM z)) _ hp hq
  intro z hz
  rw [((hF z).hasFDerivAt.sub (hM z).hasFDerivAt).fderiv]
  exact G.gate1 z hz

theorem first_secant {x z y v : ℝ} (hx : x ∈ range A.L) (hz : z ∈ range A.L) (h : x ≤ z)
    (hy : y ∈ range B.L) (hv : v ∈ W) :
    9/10*(z-x) ≤ gap G A B z y v - gap G A B x y v ∧
    gap G A B z y v - gap G A B x y v ≤ 11/10*(z-x) := by
  have hA := A.lift_secant hx hz h (toP hv)
  have hn : ‖((A.Y z v,v) : Plane) - (A.Y x v,v)‖ = A.Y z v - A.Y x v := by
    rw [Prod.norm_def]
    change max ‖A.Y z v - A.Y x v‖ ‖v-v‖ = _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have he := residual G hr (inside G A hx hv) (inside G A hz hv)
  rw [hn] at he
  have h₁ := (norm_fst_le _).trans he
  have h₂ := (norm_snd_le _).trans he
  rw [Real.norm_eq_abs] at h₁ h₂
  let c := 1/2-5/6*(v-1/2)
  change |((out G A z v).1-c)-((out G A x v).1-c)| ≤ _ at h₁
  rw [sub_sub_sub_cancel_right] at h₁
  change |((out G A z v).2-(A.Y z v-1/2+(5/6*(v-1/2))^2))-
    ((out G A x v).2-(A.Y x v-1/2+(5/6*(v-1/2))^2))| ≤ _ at h₂
  have h₂' := abs_le.mp h₂
  have hs := abs_le.mp (B.lift_slope hy (toP (output G A hz hv)) (toP (output G A hx hv)))
  unfold gap
  constructor <;> linarith

omit hr in
theorem second_secant {x y w v : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L)
    (hw : w ∈ range B.L) (h : y ≤ w) (hv : v ∈ W) :
    98/100*(w-y) ≤ gap G A B x y v - gap G A B x w v ∧
    gap G A B x y v - gap G A B x w v ≤ 102/100*(w-y) := by
  have hs := B.lift_secant hy hw h (toP (output G A hx hv))
  unfold gap
  constructor <;> linarith

theorem minimum {x y : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L) :
    ∃ v ∈ Ioo (45/100:ℝ) (55/100), gap G A B x y v = value G A B x y ∧
      (∀ w ∈ W, value G A B x y ≤ gap G A B x y w) ∧
      deriv (gap G A B x y) v = 0 := by
  have hc : ContinuousOn (gap G A B x y) W :=
    fun v hv => (derivative G A B hr hx hy hv).continuousAt.continuousWithinAt
  have hk := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨v,hv,he⟩ := hk.sInf_mem ((show W.Nonempty from ⟨_,mid⟩).image _)
  change gap G A B x y v = value G A B x y at he
  have hm (w) (hw : w ∈ W) : value G A B x y ≤ gap G A B x y w :=
    csInf_le hk.bddBelow (mem_image_of_mem _ hw)
  have h₀ := (abs_le.mp (approximation G A B hx hy mid)).2
  have hv' : v ∈ Ioo (45/100:ℝ) (55/100) := by
    refine ⟨hv.1.lt_of_ne ?_,hv.2.lt_of_ne ?_⟩
    · rintro rfl
      linarith [(abs_le.mp (approximation G A B hx hy hv)).1,hm _ mid]
    · rintro rfl
      linarith [(abs_le.mp (approximation G A B hx hy hv)).1,hm _ mid]
  have hmin : IsLocalMin (gap G A B x y) v := by
    filter_upwards [Icc_mem_nhds hv'.1 hv'.2] with w hw
    exact he.trans_le (hm w hw)
  exact ⟨v,hv',he,hm,hmin.deriv_eq_zero⟩

theorem first_min {x z y : ℝ} (hx : x ∈ range A.L) (hz : z ∈ range A.L) (h : x ≤ z)
    (hy : y ∈ range B.L) :
    9/10*(z-x) ≤ value G A B z y - value G A B x y ∧
    value G A B z y - value G A B x y ≤ 11/10*(z-x) := by
  obtain ⟨v,hv,ev,mv,_⟩ := minimum G A B hr hx hy
  obtain ⟨u,hu,eu,mu,_⟩ := minimum G A B hr hz hy
  have hv' := Ioo_subset_Icc_self hv
  have hu' := Ioo_subset_Icc_self hu
  have h₁ := first_secant G A B hr hx hz h hy hv'
  have h₂ := first_secant G A B hr hx hz h hy hu'
  constructor <;> linarith [mv u hu',mu v hv']

theorem second_min {x y w : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L)
    (hw : w ∈ range B.L) (h : y ≤ w) :
    9/10*(value G A B x y - value G A B x w) ≤ w-y ∧
    w-y ≤ 11/10*(value G A B x y - value G A B x w) := by
  obtain ⟨v,hv,ev,mv,_⟩ := minimum G A B hr hx hy
  obtain ⟨u,hu,eu,mu,_⟩ := minimum G A B hr hx hw
  have hv' := Ioo_subset_Icc_self hv
  have hu' := Ioo_subset_Icc_self hu
  have h₁ := second_secant G A B hx hy hw h hv'
  have h₂ := second_secant G A B hx hy hw h hu'
  constructor <;> linarith [mv u hu',mu v hv']

def coupled : Coupled A.h.frame B.h.frame where
  D := value G A B
  a := 9/10
  A := 11/10
  l := 9/10
  L := 11/10
  ha := by norm_num
  hA := by norm_num
  hl := by norm_num
  hL := by norm_num
  ordered := by norm_num
  first := fun _ hx _ hz h _ hy => first_min G A B hr hx hz h hy
  second := fun _ hx _ hy _ hw h => second_min G A B hr hx hy hw h

theorem sign_bound {x y : ℝ} (hx : x ∈ range A.L) (hy : y ∈ range B.L) :
    x-y-1/2-1/1000 ≤ value G A B x y ∧ value G A B x y ≤ x-y-1/2+1/1000 := by
  obtain ⟨v,hv,ev,mv,_⟩ := minimum G A B hr hx hy
  have hl := (abs_le.mp (approximation G A B hx hy (Ioo_subset_Icc_self hv))).1
  have hu := (abs_le.mp (approximation G A B hx hy mid)).2
  constructor <;> linarith [mv _ mid,sq_nonneg (5/6*(v-1/2))]

theorem zero :
    ∃ x ∈ range A.L, ∃ y ∈ range B.L, value G A B x y = 0 := by
  apply (coupled G A B hr).zero (9/10) (9/5) (by norm_num) (by norm_num)
    (A.h.thirds_thick rfl) (B.h.fifths_thick rfl)
  · change (1:ℝ) ≤ ((9/10)*(9/10)/((11/10)*(11/10))*(9/10))*(9/5)
    norm_num
  · have hy := (B.h.left zeros).1
    rw [cons_zeros] at hy
    change value G A B (A.L zeros) (B.L zeros) < 0
    linarith [A.h.low,(sign_bound G A B hr (mem_range_self zeros) (mem_range_self zeros)).2]
  · change 0 < value G A B (A.L ones) (B.L zeros)
    linarith [A.h.high,B.h.low,
      (sign_bound G A B hr (mem_range_self ones) (mem_range_self zeros)).1]
  · have hx := (A.h.right ones).2
    rw [cons_ones] at hx
    change value G A B (A.L ones) (B.L ones) < 0
    linarith [B.h.high,(sign_bound G A B hr (mem_range_self ones) (mem_range_self ones)).2]

end Contact

/-- A physical tangency with its two actual plaque labels. The input
and output belong to the gaps separating the two pairs of strips. -/
theorem gate_contact {r : ℕ} {F : CrDiffeo r Plane} (G : Good F) (hr : 1 ≤ r)
    (A : Plaques G.C.dual (1/3)) (B : Plaques G.C (2/5)) :
    ∃ x ∈ range A.L, ∃ y ∈ range B.L,
    ∃ v ∈ Ioo (45/100:ℝ) (55/100), ∃ a ∈ Ioo (1/3+1/100:ℝ) (2/3-1/100),
    F (A.Y x v,v) = (a,B.Y y a) ∧
    let u := fderiv ℝ (⇑F) (A.Y x v,v) (deriv (A.Y x) v,1)
    u.2 = deriv (B.Y y) a * u.1 := by
  obtain ⟨x,hx,y,hy,hz⟩ := Contact.zero G A B hr
  obtain ⟨v,hv,he,_,hd⟩ := Contact.minimum G A B hr hx hy
  have hv' := Ioo_subset_Icc_self hv
  refine ⟨x,hx,y,hy,v,hv,(Contact.out G A x v).1,
    Contact.toV (Contact.output G A hx hv'),?_,?_⟩
  · exact Prod.ext rfl (sub_eq_zero.mp (he.trans hz))
  · exact sub_eq_zero.mp ((Contact.derivative G A B hr hx hy hv').deriv.symm.trans hd)


end LinkedHorseshoe.Flex
