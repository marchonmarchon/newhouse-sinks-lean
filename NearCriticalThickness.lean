import FiniteBranchThickness
import TentThickness

/-! A finite, checkable first-level geometry criterion for the near-critical
quotient. The quotient must be supplied by the invariant-foliation theorem;
this module proves the thickness bound for its actual inverse-branch limit. -/
noncomputable section
namespace NearCriticalThickness
open Set NewhouseGap SignedDistortion FiniteBranchThickness
variable (N : ℕ)
abbrev Symbol := Fin (N+1)

structure OrderedStrips (B : Branches (Symbol N)) where
  l : ℕ → ℝ
  u : ℕ → ℝ
  nondegenerate : ∀ j ≤ N, l j < u j
  inside : ∀ j ≤ N, 0 ≤ l j ∧ u j ≤ 1
  leftmost : l N = 0
  rightmost : u 0 = 1
  adjacent : ∀ j < N, u (j+1) < l j
  image_eq : ∀ j : Symbol N, B.f j '' I = Icc (l j.val) (u j.val)

variable {N} {B : Branches (Symbol N)} (A : OrderedStrips N B)

namespace OrderedStrips

theorem strip_order {i j : ℕ} (hij : i<j) (hj : j≤N) : A.u j < A.l i := by
  have aux : ∀ k : ℕ, i+k+1≤N → A.u (i+k+1)<A.l i := by
    intro k
    induction k with
    | zero => intro h; simpa using A.adjacent i (by omega)
    | succ k ih =>
      intro h
      have h₁ := A.adjacent (i+k+1) (by omega)
      have h₂ := A.nondegenerate (i+k+1) (by omega)
      have h₃ := ih (by omega)
      have he : i+(k+1)+1=i+k+1+1 := by omega
      rw [he]
      exact h₁.trans (h₂.trans h₃)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=i+k+1 := ⟨j-i-1,by omega⟩
  subst j
  exact aux k hj

theorem l_end (j : Symbol N) : IsEnd B (A.l j.val) := by
  have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  have hn := A.nondegenerate j.val hj
  have hx : A.l j.val ∈ B.f j '' I := by rw [A.image_eq]; exact ⟨le_rfl,hn.le⟩
  obtain ⟨t,ht,he⟩ := hx
  have h0 : B.f j 0 ∈ Icc (A.l j.val) (A.u j.val) := by
    rw [← A.image_eq]; exact ⟨0,zero_mem,rfl⟩
  have h1 : B.f j 1 ∈ Icc (A.l j.val) (A.u j.val) := by
    rw [← A.image_eq]; exact ⟨1,one_mem,rfl⟩
  rcases B.orient j with hm | hm
  · refine ⟨j,Or.inl ?_⟩
    by_cases h : t=0
    · simpa [h] using he.symm
    · have hh := hm zero_mem ht (lt_of_le_of_ne ht.1 (Ne.symm h))
      linarith [h0.1]
  · refine ⟨j,Or.inr ?_⟩
    by_cases h : t=1
    · simpa [h] using he.symm
    · have hh := hm ht one_mem (lt_of_le_of_ne ht.2 h)
      linarith [h1.1]

theorem u_end (j : Symbol N) : IsEnd B (A.u j.val) := by
  have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  have hn := A.nondegenerate j.val hj
  have hx : A.u j.val ∈ B.f j '' I := by rw [A.image_eq]; exact ⟨hn.le,le_rfl⟩
  obtain ⟨t,ht,he⟩ := hx
  have h0 : B.f j 0 ∈ Icc (A.l j.val) (A.u j.val) := by
    rw [← A.image_eq]; exact ⟨0,zero_mem,rfl⟩
  have h1 : B.f j 1 ∈ Icc (A.l j.val) (A.u j.val) := by
    rw [← A.image_eq]; exact ⟨1,one_mem,rfl⟩
  rcases B.orient j with hm | hm
  · refine ⟨j,Or.inr ?_⟩
    by_cases h : t=1
    · simpa [h] using he.symm
    · have hh := hm ht one_mem (lt_of_le_of_ne ht.2 h)
      linarith [h1.2]
  · refine ⟨j,Or.inl ?_⟩
    by_cases h : t=0
    · simpa [h] using he.symm
    · have hh := hm zero_mem ht (lt_of_le_of_ne ht.1 (Ne.symm h))
      linarith [h0.2]

theorem strip_mem {j : ℕ} (hj : j≤N) {x : ℝ} (hx : x ∈ Icc (A.l j) (A.u j)) :
    x ∈ RootImage B := by
  let s : Symbol N := ⟨j,by omega⟩
  apply mem_iUnion.mpr
  refine ⟨s,?_⟩
  rw [A.image_eq]
  exact hx

/-- Every point not in a first-level strip lies in an adjacent gap.
This is proved by choosing the first strip whose left endpoint is below it. -/
theorem adjacent_cover (x : ℝ) (hx : x ∈ I) (hn : x ∉ RootImage B) :
    ∃ j < N, A.u (j+1)<x ∧ x<A.l j := by
  classical
  have he : ∃ j : ℕ, j≤N ∧ A.l j≤x := ⟨N,le_rfl,by rw [A.leftmost]; exact hx.1⟩
  let k := Nat.find he
  have hk : k≤N ∧ A.l k≤x := Nat.find_spec he
  have hu : A.u k<x := by
    by_contra! h
    exact hn (A.strip_mem hk.1 ⟨hk.2,h⟩)
  have hpos : 0<k := by
    by_contra! hh
    have hz : k=0 := by omega
    rw [hz,A.rightmost] at hu
    linarith [hx.2]
  let j := k-1
  have hj : j+1=k := by dsimp [j]; omega
  have hjN : j<N := by omega
  have hlt : x<A.l j := by
    by_contra! h
    have hh := Nat.find_min' he (show j≤N ∧ A.l j≤x from ⟨by omega,h⟩)
    change k≤j at hh
    omega
  exact ⟨j,hjN,by simpa only [hj] using hu,hlt⟩

noncomputable def cut (j : ℕ) (hj : j<N) : Cut B where
  l := A.l (j+1)
  a := A.u (j+1)
  b := A.l j
  r := A.u j
  l_mem := ⟨(A.inside (j+1) (by omega)).1,
    (A.nondegenerate (j+1) (by omega)).le.trans (A.inside (j+1) (by omega)).2⟩
  r_mem := ⟨(A.inside j (by omega)).1.trans (A.nondegenerate j (by omega)).le,(A.inside j (by omega)).2⟩
  la := A.nondegenerate (j+1) (by omega)
  ab := A.adjacent j hj
  br := A.nondegenerate j (by omega)
  a_end := A.u_end ⟨j+1,by omega⟩
  b_end := A.l_end ⟨j,by omega⟩
  left_cover := fun _ hx => A.strip_mem (by omega) hx
  right_cover := fun _ hx => A.strip_mem (by omega) hx
  gap := by
    intro x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [A.image_eq] at hi
    have hiN : i.val≤N := by omega
    rcases le_or_gt i.val j with ho | ho
    · by_cases e : i.val=j
      · rw [e] at hi; linarith [hi.1,hx.2]
      · have hs := A.strip_order (show i.val<j by omega) (show j≤N by omega)
        linarith [hi.1,hx.2,A.nondegenerate j (by omega)]
    · by_cases e : i.val=j+1
      · rw [e] at hi; linarith [hi.2,hx.1]
      · have hs := A.strip_order (show j+1 < i.val by omega) hiN
        linarith [hi.2,hx.1,A.nondegenerate (j+1) (by omega)]

noncomputable def system : System (Symbol N) where
  toBranches := B
  endpoints := by
    constructor
    · rw [← A.leftmost]; exact A.l_end ⟨N,by omega⟩
    · rw [← A.rightmost]; exact A.u_end ⟨0,by omega⟩
  separate := by
    intro i j hne
    rw [A.image_eq,A.image_eq]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h : i.val≠j.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne h with ho | ho
    · linarith [A.strip_order ho (show j.val≤N by omega),hx.1,hy.2]
    · linarith [A.strip_order ho (show i.val≤N by omega),hy.1,hx.2]
  cuts := by
    intro x hx hn
    obtain ⟨j,hj,h⟩ := A.adjacent_cover x hx hn
    exact ⟨A.cut j hj,h⟩

theorem thick (τ : ℝ) (hτ : 0≤τ)
    (h : ∀ j < N, τ*(A.l j-A.u (j+1)) ≤ A.u (j+1)-A.l (j+1) ∧
                   τ*(A.l j-A.u (j+1)) ≤ A.u j-A.l j) :
    Thick A.system.frame (τ/B.D) := by
  apply A.system.finite_branch_thick τ hτ
  intro x hx hn
  obtain ⟨j,hj,hx'⟩ := A.adjacent_cover x hx hn
  exact ⟨A.cut j hj,hx',(h j hj).1,(h j hj).2⟩

end OrderedStrips
export OrderedStrips (strip_order l_end u_end strip_mem adjacent_cover cut system thick)

/-- The actual unperturbed tent-survivor strip endpoints, normalized
from [a_N,b_N] to [0,1]. -/
def normalize (N : ℕ) (x : ℝ) : ℝ :=
  (x-TentSurvivor.a N)/(TentSurvivor.b N-TentSurvivor.a N)
def refL (N j : ℕ) : ℝ := normalize N (TentSurvivor.lo N j)
def refU (N j : ℕ) : ℝ := normalize N (TentSurvivor.hi N j)
def gapFloor (N : ℕ) : ℝ := TentSurvivor.r N*TentSurvivor.baseWidth N /
  (TentSurvivor.b N-TentSurvivor.a N)

theorem hull_pos (N : ℕ) (hN : 1≤N) : 0<TentSurvivor.b N-TentSurvivor.a N := by
  obtain ⟨ha,hb⟩ := TentSurvivor.a_bounds N hN
  unfold TentSurvivor.b; linarith

theorem floor_pos (N : ℕ) (hN : 1≤N) : 0<gapFloor N := by
  unfold gapFloor
  exact div_pos (mul_pos (TentSurvivor.r_pos N) (TentSurvivor.base_pos N hN)) (hull_pos N hN)

theorem ref_gap (N j : ℕ) :
    refL N j-refU N (j+1) = TentSurvivor.r j*TentSurvivor.baseWidth N /
      (TentSurvivor.b N-TentSurvivor.a N) := by
  unfold refL refU normalize
  rw [← sub_div]
  congr 1
  unfold TentSurvivor.lo TentSurvivor.hi TentSurvivor.baseWidth TentSurvivor.c TentSurvivor.b
  rw [TentSurvivor.r_succ]; ring

theorem ref_width (N j : ℕ) : refU N j-refL N j =
    TentSurvivor.r j*(TentSurvivor.b N-TentSurvivor.c N) /
    (TentSurvivor.b N-TentSurvivor.a N) := by
  unfold refU refL normalize
  rw [← sub_div]
  congr 1
  unfold TentSurvivor.hi TentSurvivor.lo; ring

theorem ref_ratios (N j : ℕ) (hN : 1≤N) (hj : j<N) :
    gapFloor N ≤ refL N j-refU N (j+1) ∧
    TentSurvivor.tau N*(refL N j-refU N (j+1)) = refU N (j+1)-refL N (j+1) ∧
    TentSurvivor.tau N*(refL N j-refU N (j+1)) ≤ refU N j-refL N j := by
  have hp := hull_pos N hN
  have hi := TentSurvivor.tau_identity N hN
  rw [ref_gap N j,ref_width,ref_width,TentSurvivor.r_succ]
  constructor
  · unfold gapFloor
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (TentSurvivor.r_antitone (show j≤N by omega)) (TentSurvivor.base_pos N hN).le) hp.le
  · constructor
    · unfold TentSurvivor.baseWidth
      field_simp [hp.ne'] <;> nlinarith only [hi,congrArg (fun z : ℝ => TentSurvivor.r j*z) hi]
    · unfold TentSurvivor.baseWidth
      apply (le_div_iff₀ hp).mpr
      have he : TentSurvivor.tau N*(TentSurvivor.r j*(TentSurvivor.a N/2) /
          (TentSurvivor.b N-TentSurvivor.a N))*(TentSurvivor.b N-TentSurvivor.a N) =
          TentSurvivor.tau N*(TentSurvivor.r j*(TentSurvivor.a N/2)) := by field_simp [hp.ne']
      rw [he]
      have hnon : 0≤TentSurvivor.r j*(TentSurvivor.b N-TentSurvivor.c N) :=
        mul_nonneg (TentSurvivor.r_pos j).le (sub_nonneg.mpr (TentSurvivor.c_bounds N hN).2.1.le)
      nlinarith only [congrArg (fun z : ℝ => TentSurvivor.r j*z) hi,hnon]

/-- Quantitative perturbation of adjacent interval/gap ratios. The
perturbation tolerance is relative to the *smallest* original gap. -/
theorem perturbed_ratio (g w g' w' T η ε G : ℝ)
    (hg : G≤g) (hη : 0≤η) (hηT : η≤T)
    (hsmall : 2*ε≤η*G) (hw : T*g≤w)
    (hge : g'≤g+2*ε) (hwe : w-2*ε≤w') :
    ((T-η)/(1+η))*g'≤w' := by
  have hηg : 2*ε≤η*g := hsmall.trans (mul_le_mul_of_nonneg_left hg hη)
  have hd : 0<1+η := by linarith
  have ht : 0≤T-η := sub_nonneg.mpr hηT
  have h₁ : g'≤(1+η)*g := by linarith
  have h₂ : (T-η)*g≤w' := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ ht
  have h₄ := mul_le_mul_of_nonneg_right h₂ hd.le
  have hh : (T-η)*g'≤w'*(1+η) := by nlinarith only [h₃,h₄]
  calc
    _ = ((T-η)*g')/(1+η) := by ring
    _ ≤ _ := (div_le_iff₀ hd).mpr hh

/-- A C⁰ endpoint error plus a C¹ log-derivative distortion bound gives
an explicit near-continuity bound on the perturbed quotient thickness. -/
theorem near_critical_thick (hN : 1≤N) (η ε : ℝ) (hη : 0≤η)
    (hηT : η≤TentSurvivor.tau N)
    (hsmall : 2*ε≤η*gapFloor N)
    (hends : ∀ j≤N, |A.l j-refL N j|≤ε ∧ |A.u j-refU N j|≤ε) :
    Thick A.system.frame (((TentSurvivor.tau N-η)/(1+η))/B.D) := by
  apply A.thick _ (div_nonneg (sub_nonneg.mpr hηT) (by linarith))
  intro j hj
  obtain ⟨hg,hL,hR⟩ := ref_ratios N j hN hj
  obtain ⟨el,eu⟩ := hends j (by omega)
  obtain ⟨el',eu'⟩ := hends (j+1) (by omega)
  have hge : A.l j-A.u (j+1)≤refL N j-refU N (j+1)+2*ε := by
    linarith [(abs_le.mp el).2,(abs_le.mp eu').1]
  exact ⟨perturbed_ratio _ _ _ _ _ _ _ _ hg hη hηT hsmall hL.le hge
      (by linarith [(abs_le.mp eu').1,(abs_le.mp el').2]),
    perturbed_ratio _ _ _ _ _ _ _ _ hg hη hηT hsmall hR hge
      (by linarith [(abs_le.mp eu).1,(abs_le.mp el).2])⟩

end NearCriticalThickness
end
