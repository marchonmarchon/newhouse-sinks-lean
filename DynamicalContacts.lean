import Mathlib.Analysis.Calculus.Deriv.Pow
import DynamicalCantor
import LeafTangencies
import LeafHolonomy

/-!
# Persistent accumulation of quadratic contacts with long-period labels

The inverse branches are genuine scalar systems. The input consists of
their first-level bounds, ordered leaves, and a contact chart identifying
the two projected heights. Only the base parameter has to satisfy strict
linkage and a strict thickness margin. Both labels have arbitrarily long
least period for the corresponding expanding maps. No identification with
a homoclinic class of an ambient diffeomorphism is asserted.
-/

noncomputable section
namespace DynamicalContacts
open Set Function Filter Topology LeafTangencies LeafHolonomy

abbrev SystemData := DynamicalCantor.System
abbrev Label (S : SystemData) := ↥S.presentation.limitSet

/-- First-level ratios, with the secant distortion loss. -/
structure BranchBudget (S : SystemData) where
  thickness : ℝ
  pos : 0 < thickness
  left : thickness * (S.toBranches.D * S.g) ≤ S.l
  right : thickness * (S.toBranches.D * S.g) ≤ S.r

theorem BranchBudget.thick {S : SystemData} (b : BranchBudget S) :
    NewhouseGap.Thick S.presentation.frame b.thickness :=
  S.dynamical_thickness_ranked b.thickness b.pos.le b.left b.right

variable {P : Type*} [TopologicalSpace P] {S T : SystemData}
  (L : LeafChart P (Label S) (Label T))

def longContacts (N : ℕ) : Set P :=
  {p | ∃ (x : Label S) (y : Label T),
    N < minimalPeriod S.forward x.val ∧ N < minimalPeriod T.forward y.val ∧
      L.QuadraticContact p x y}

theorem approximate_contact (N : ℕ)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (hcross : L.LocalCrossing) (p : P) (hcontact : ∃ l, L.difference p l = 0) :
    p ∈ closure (longContacts L N) := by
  have hG := (S.dense_long_periodic N).prod (T.dense_long_periodic N)
  refine closure_mono ?_ (L.mem_closure_good_parameters _ hG hlabel hparam hcross p hcontact)
  rintro q ⟨l,hl,he⟩
  exact ⟨l.1,l.2,hl.1,hl.2,L.contact_of_difference q l he⟩

/-- The bridge ratio after the two critical-height projections. -/
def product (b : BranchBudget S) (e : BranchBudget T)
    (C : P → OrderedLeaves S.presentation.frame)
    (D : P → OrderedLeaves T.presentation.frame) (q : P) : ℝ :=
  ((C q).heightChart.m / (C q).heightChart.M * b.thickness) *
    ((D q).heightChart.m / (D q).heightChart.M * e.thickness)

/-- The neighborhood works simultaneously for every requested period
threshold. For each N its contact parameters are dense there. -/
theorem robust_long_contacts (b : BranchBudget S) (e : BranchBudget T)
    (C : P → OrderedLeaves S.presentation.frame)
    (D : P → OrderedLeaves T.presentation.frame)
    (hC : ∀ p (x : Label S), L.height p x = (C p).height x.val)
    (hD : ∀ p (y : Label T), L.stableHeight p y = (D p).height y.val)
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (htrans : ∀ p l, L.difference p l = 0 →
      ∃ (α : ℝ → P) (d : ℝ), Continuous α ∧ α 0 = p ∧ d ≠ 0 ∧
        HasDerivAt (fun t => L.difference (α t) l) d 0)
    (p : P) (c₀ : ContinuousAt (fun q => (C q).height 0) p)
    (c₁ : ContinuousAt (fun q => (C q).height 1) p)
    (d₀ : ContinuousAt (fun q => (D q).height 0) p)
    (d₁ : ContinuousAt (fun q => (D q).height 1) p)
    (hcont : ContinuousAt (product b e C D) p) (hprod : 1 < product b e C D p)
    (h₁ : (C p).height 0 < (D p).height 0) (h₂ : (D p).height 0 < (C p).height 1)
    (h₃ : (C p).height 1 < (D p).height 1) :
    p ∈ interior (⋂ N : ℕ, closure (longContacts L N)) := by
  have hlabel (q : P) : Continuous (L.difference q) := by
    have h₁q : Continuous (L.height q) := by
      rw [show L.height q = fun x => (C q).height x.val from funext (hC q)]
      exact continuousOn_iff_continuous_restrict.mp (C q).height_continuous
    have h₂q : Continuous (L.stableHeight q) := by
      rw [show L.stableHeight q = fun y => (D q).height y.val from funext (hD q)]
      exact continuousOn_iff_continuous_restrict.mp (D q).height_continuous
    exact (h₁q.comp continuous_fst).sub (h₂q.comp continuous_snd)
  have hbound : ∀ᶠ q in 𝓝 p, 1 ≤ product b e C D q :=
    (hcont.eventually (eventually_gt_nhds hprod)).mono fun _ h => le_of_lt h
  have hpersist := HolonomyThickness.persistent_intersection
    (fun q => (C q).heightChart) (fun q => (D q).heightChart) b.thickness e.thickness
    b.pos e.pos b.thick e.thick p c₀ c₁ d₀ d₁ hbound h₁ h₂ h₃
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ q in 𝓝 p, q ∈ ⋂ N : ℕ, closure (longContacts L N)
  filter_upwards [hpersist] with q hq
  obtain ⟨x,hx,y,hy,hxy⟩ := hq
  have hc : ∃ l, L.difference q l = 0 := by
    let a : Label S := ⟨x,hx⟩
    let z : Label T := ⟨y,hy⟩
    exact ⟨(a,z), sub_eq_zero.mpr ((hC q a).trans (hxy.trans (hD q z).symm))⟩
  exact mem_iInter.mpr fun N =>
    approximate_contact L N hlabel hparam (L.crossing_of_derivative htrans) q hc


/-! ## A concrete family attaining the borderline thickness product -/

/-- Inverse branches x/3 and 2/3 + x/3. -/
def thirds : SystemData where
  f b x := (if b then 2/3 else 0) + (1/3)*x
  df _ _ := 1/3
  ρ := 1/3
  L := 0
  ρ_pos := by norm_num
  ρ_lt := by norm_num
  L_nonneg := le_rfl
  maps := by
    intro b x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    cases b <;> simp [BoundedDistortion.I] <;> constructor <;> linarith
  deriv := by
    intro b x hx
    simpa using (((hasDerivAt_id' x).const_mul (1/3 : ℝ)).const_add (if b then (2/3:ℝ) else 0))
  pos := by intros; norm_num
  upper := by intros; exact le_rfl
  log_lip := by intros; simp
  left_zero := by norm_num
  right_one := by norm_num
  gap := by norm_num

theorem thirds_thick : NewhouseGap.Thick thirds.presentation.frame 1 := by
  have hD : thirds.toBranches.D = 1 := by
    change Real.exp ((0 : ℝ) / (1-1/3)) = 1
    simp
  apply thirds.dynamical_thickness_ranked 1 zero_le_one
  · rw [hD]
    change (1:ℝ) * (1 * ((2/3 + 1/3*0) - (0 + 1/3*1))) ≤ 0 + 1/3*1
    norm_num
  · rw [hD]
    change (1:ℝ) * (1 * ((2/3 + 1/3*0) - (0 + 1/3*1))) ≤ 1 - (2/3 + 1/3*0)
    norm_num

theorem parabola_derivative (a z : ℝ) :
    HasDerivAt (fun u : ℝ => a + u^2) (2*z) z := by
  simpa using (((hasDerivAt_id' z).pow 2).const_add a)

/-- A family of parabolas at critical heights x and horizontal lines
at heights y + p, with x and y in the middle-thirds Cantor set. -/
def quadratic : LeafChart ℝ (Label thirds) (Label thirds) where
  unstableGraph _ x z := x.val + z^2
  critical _ _ := 0
  stableHeight p y := y.val + p
  first := by
    intro p x
    simpa using parabola_derivative x.val 0
  second := by
    intro p x
    refine ⟨2,by norm_num,?_⟩
    have he : deriv (fun z : ℝ => x.val + z^2) = fun z => 2*z :=
      funext fun z => (parabola_derivative x.val z).deriv
    rw [he]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)

theorem quadratic_crossing : quadratic.LocalCrossing := by
  apply quadratic.crossing_of_derivative
  intro p l hl
  refine ⟨fun u => u+p, -1, by fun_prop, zero_add _, by norm_num, ?_⟩
  change HasDerivAt (fun u : ℝ => (l.1.val + (0:ℝ)^2) - (l.2.val + (u+p))) (-1) 0
  exact ((((hasDerivAt_id' (0:ℝ)).add_const p).const_add l.2.val).const_sub
    (l.1.val + (0:ℝ)^2))

/-- For every minimum period requirement the closure of the quadratic
contact parameters in this explicit family is exactly [−1, 1]. -/
theorem quadratic_closure (N : ℕ) :
    closure (longContacts quadratic N) = Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro p ⟨x,y,_,_,z,d,he,hz,_,_⟩
    change x.val + z^2 = y.val + p at he
    have h0 : 2*z = 0 := (parabola_derivative x.val z).unique hz
    have hz0 : z = 0 := by linarith
    rw [hz0] at he
    have hx : 0 ≤ x.val ∧ x.val ≤ 1 := thirds.presentation.frame.bounded x.property
    have hy : 0 ≤ y.val ∧ y.val ≤ 1 := thirds.presentation.frame.bounded y.property
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · intro p hp
    have hdiff := HolonomyThickness.self_difference thirds.presentation.frame thirds_thick
    change {d | ∃ x ∈ thirds.presentation.limitSet, ∃ y ∈ thirds.presentation.limitSet,
      x - y = d} = Icc (0-1:ℝ) (1-0) at hdiff
    simp only [zero_sub,sub_zero] at hdiff
    rw [← hdiff] at hp
    obtain ⟨x,hx,y,hy,he⟩ := hp
    refine approximate_contact quadratic N ?_ ?_ quadratic_crossing p ?_
    · intro q
      change Continuous (fun l : Label thirds × Label thirds =>
        l.1.val + (0:ℝ)^2 - (l.2.val + q))
      fun_prop
    · intro l
      change Continuous (fun q : ℝ => l.1.val + (0:ℝ)^2 - (l.2.val + q))
      fun_prop
    · refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
      change x + (0:ℝ)^2 - (y+p) = 0
      linarith


end DynamicalContacts
end
