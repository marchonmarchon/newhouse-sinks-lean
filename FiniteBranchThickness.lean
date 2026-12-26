import SignedDistortion
import RankedBridges

/-! Finite-branch interval systems, including orientation reversal.
The cut coverage and endpoint preimages are finite first-level geometry;
all deeper gap witnesses and their thickness bounds are deduced. -/
noncomputable section
namespace FiniteBranchThickness
open Set NewhouseGap SignedDistortion
variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev RootImage (B : Branches S) : Set ℝ := ⋃ j : S, B.f j '' I

def IsEnd (B : Branches S) (x : ℝ) : Prop :=
  ∃ j : S, x = B.f j 0 ∨ x = B.f j 1

structure Cut (B : Branches S) where
  l : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  l_mem : l ∈ I
  r_mem : r ∈ I
  la : l < a
  ab : a < b
  br : b < r
  a_end : IsEnd B a
  b_end : IsEnd B b
  left_cover : Icc l a ⊆ RootImage B
  right_cover : Icc b r ⊆ RootImage B
  gap : ∀ x ∈ Ioo a b, x ∉ RootImage B

structure System (S : Type*) extends Branches S where
  endpoints : IsEnd toBranches 0 ∧ IsEnd toBranches 1
  separate : ∀ i j, i ≠ j → Disjoint (f i '' I) (f j '' I)
  cuts : ∀ x ∈ I, x ∉ RootImage toBranches →
    ∃ c : Cut toBranches, x ∈ Ioo c.a c.b

variable (A : System S)

def words : ℕ → Finset (List S)
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun j => (words n).image (List.cons j))

theorem mem_words (n : ℕ) (w : List S) : w ∈ words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih => cases w <;> simp [words,ih]

namespace System

def stage (n : ℕ) : Set ℝ := ⋃ w ∈ (↑(words (S := S) n) : Set (List S)), A.toBranches.word w '' I

theorem mem_stage (n : ℕ) (x : ℝ) : x ∈ A.stage n ↔
    ∃ w : List S, w.length=n ∧ ∃ t ∈ I, A.toBranches.word w t=x := by
  simp [stage,mem_words]

theorem stage_zero : A.stage 0 = I := by
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw,t,ht,he⟩ := (A.mem_stage _ _).mp hx
    exact he ▸ A.toBranches.word_maps w ht
  · intro hx
    exact (A.mem_stage _ _).mpr ⟨[],rfl,x,hx,rfl⟩

theorem stage_subset (n : ℕ) : A.stage n ⊆ I := by
  intro x hx
  obtain ⟨w,hw,t,ht,he⟩ := (A.mem_stage _ _).mp hx
  exact he ▸ A.toBranches.word_maps w ht

theorem stage_succ (n : ℕ) (x : ℝ) : x ∈ A.stage (n+1) ↔
    ∃ j : S, ∃ t ∈ A.stage n, A.toBranches.f j t=x := by
  constructor
  · intro hx
    obtain ⟨w,hw,t,ht,he⟩ := (A.mem_stage _ _).mp hx
    cases w with
    | nil => simp at hw
    | cons j v =>
      have hv : v.length=n := by simpa using hw
      exact ⟨j,A.toBranches.word v t,(A.mem_stage _ _).mpr ⟨v,hv,t,ht,rfl⟩,he⟩
  · rintro ⟨j,t,ht,he⟩
    obtain ⟨v,hv,y,hy,ey⟩ := (A.mem_stage _ _).mp ht
    exact (A.mem_stage _ _).mpr ⟨j::v,by simp [hv],y,hy,by simpa [SignedDistortion.word,ey] using he⟩

theorem stage_step (n : ℕ) : A.stage (n+1) ⊆ A.stage n := by
  induction n with
  | zero => rw [A.stage_zero]; exact A.stage_subset 1
  | succ n ih =>
    intro x hx
    obtain ⟨j,t,ht,he⟩ := (A.stage_succ _ _).mp hx
    exact (A.stage_succ _ _).mpr ⟨j,t,ih ht,he⟩

theorem stage_nested {n m : ℕ} (h : n ≤ m) : A.stage m ⊆ A.stage n := by
  induction m,h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m hm ih => exact (A.stage_step m).trans ih

theorem stage_compact (n : ℕ) : IsCompact (A.stage n) := by
  unfold stage
  apply (words (S := S) n).finite_toSet.isCompact_biUnion
  intro w hw
  exact isCompact_Icc.image_of_continuousOn (A.toBranches.word_cont w)

def limitSet : Set ℝ := ⋂ n, A.stage n

theorem limit_compact : IsCompact A.limitSet := by
  have hc : IsClosed A.limitSet := isClosed_iInter (fun n => (A.stage_compact n).isClosed)
  exact (A.stage_compact 0).of_isClosed_subset hc (fun x hx => mem_iInter.mp hx 0)

theorem zero_mem : (0:ℝ) ∈ I := by norm_num [I]
theorem one_mem : (1:ℝ) ∈ I := by norm_num [I]

theorem endpoint_stage (n : ℕ) : (0:ℝ) ∈ A.stage n ∧ (1:ℝ) ∈ A.stage n := by
  induction n with
  | zero => rw [A.stage_zero]; exact ⟨zero_mem,one_mem⟩
  | succ n ih =>
    constructor
    · obtain ⟨j,hj | hj⟩ := A.endpoints.1
      · exact (A.stage_succ _ _).mpr ⟨j,0,ih.1,hj.symm⟩
      · exact (A.stage_succ _ _).mpr ⟨j,1,ih.2,hj.symm⟩
    · obtain ⟨j,hj | hj⟩ := A.endpoints.2
      · exact (A.stage_succ _ _).mpr ⟨j,0,ih.1,hj.symm⟩
      · exact (A.stage_succ _ _).mpr ⟨j,1,ih.2,hj.symm⟩

noncomputable def frame : Frame where
  carrier := A.limitSet
  compact := A.limit_compact
  lo := 0
  hi := 1
  lo_mem := mem_iInter.mpr (fun n => (A.endpoint_stage n).1)
  hi_mem := mem_iInter.mpr (fun n => (A.endpoint_stage n).2)
  bounded := fun x hx => A.stage_subset 0 (mem_iInter.mp hx 0)

theorem prefix_stage (w : List S) (n : ℕ) {x : ℝ} (hx : x ∈ A.stage n) :
    A.toBranches.word w x ∈ A.stage (w.length+n) := by
  obtain ⟨v,hv,y,hy,he⟩ := (A.mem_stage _ _).mp hx
  refine (A.mem_stage _ _).mpr ⟨w++v,by simp [hv],y,hy,?_⟩
  rw [A.toBranches.word_append,he]

theorem prefix_limit (w : List S) {x : ℝ} (hx : x ∈ A.limitSet) :
    A.toBranches.word w x ∈ A.limitSet := by
  apply mem_iInter.mpr
  intro n
  exact A.stage_nested (show n ≤ w.length+n by omega) (A.prefix_stage w n (mem_iInter.mp hx n))

theorem root_endpoint_limit {x : ℝ} (hx : IsEnd A.toBranches x) : x ∈ A.limitSet := by
  obtain ⟨j,h | h⟩ := hx
  · rw [h]
    exact A.prefix_limit [j] A.frame.lo_mem
  · rw [h]
    exact A.prefix_limit [j] A.frame.hi_mem

theorem root_stage {x : ℝ} (hx : x ∈ RootImage A.toBranches) : x ∈ A.stage 1 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨t,ht,he⟩ := hj
  exact (A.stage_succ 0 x).mpr ⟨j,t,by rwa [A.stage_zero],he⟩

/-- A point inside a word-cylinder can survive one more stage only if
its preimage survives the first-level cut. Distinct words do not meet. -/
theorem root_of_longer (w v : List S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hlen : v.length=w.length+1) (he : A.toBranches.word w x=A.toBranches.word v y) : x ∈ RootImage A.toBranches := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      have hv : v.length=0 := by simpa using hlen
      have hv' : v=[] := List.length_eq_zero_iff.mp hv
      subst v
      exact mem_iUnion.mpr ⟨j,y,hy,he.symm⟩
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      have hi := A.toBranches.word_maps w hx
      have hj := A.toBranches.word_maps v hy
      have h : i=j := by
        by_contra hn
        have hleft : A.toBranches.word (i::w) x ∈ A.toBranches.f i '' I := ⟨A.toBranches.word w x,hi,rfl⟩
        have hright : A.toBranches.word (i::w) x ∈ A.toBranches.f j '' I := ⟨A.toBranches.word v y,hj,he.symm⟩
        exact Set.disjoint_left.mp (A.separate i j hn) hleft hright
      subst j
      have hh : A.toBranches.word w x=A.toBranches.word v y := A.toBranches.word_inj [i] (x := A.toBranches.word w x) (y := A.toBranches.word v y) hi hj he
      exact ih v (by simpa using hlen) hh

theorem prefix_removed (w : List S) {x : ℝ} (hx : x ∈ I) (h : x ∉ RootImage A.toBranches) :
    A.toBranches.word w x ∉ A.stage (w.length+1) := by
  intro hz
  obtain ⟨v,hv,y,hy,he⟩ := (A.mem_stage _ _).mp hz
  exact h (A.root_of_longer w v hx hy hv he.symm)

/-- Images of the two retained children, and of the removed open gap. -/
structure ImageCut (w : List S) where
  l : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  l_mem : l ∈ I
  r_mem : r ∈ I
  ab : a<b
  a_mem : a ∈ A.limitSet
  b_mem : b ∈ A.limitSet
  left_cover : Icc l a ⊆ A.stage (w.length+1)
  right_cover : Icc b r ⊆ A.stage (w.length+1)
  gap : ∀ x ∈ Ioo a b, x ∉ A.stage (w.length+1)

theorem cut_inside (c : Cut A.toBranches) : c.a ∈ I ∧ c.b ∈ I := by
  exact ⟨⟨c.l_mem.1.trans c.la.le,c.ab.le.trans (c.br.le.trans c.r_mem.2)⟩,
    ⟨c.l_mem.1.trans (c.la.le.trans c.ab.le),c.br.le.trans c.r_mem.2⟩⟩

/-- The first-level cut is transported through an increasing or decreasing
word. Both the geometry and the width estimates are transported. -/
theorem image_cut (w : List S) (c : Cut A.toBranches) (t : ℝ) (ht : t ∈ Ioo c.a c.b)
    (τ : ℝ) (hτ : 0 ≤ τ) (hl : τ*(c.b-c.a) ≤ c.a-c.l)
    (hr : τ*(c.b-c.a) ≤ c.r-c.b) :
    ∃ C : A.ImageCut w, A.toBranches.word w t ∈ Ioo C.a C.b ∧
      (τ/A.toBranches.D)*(C.b-C.a) ≤ C.a-C.l ∧ (τ/A.toBranches.D)*(C.b-C.a) ≤ C.r-C.b := by
  obtain ⟨ha,hb⟩ := A.cut_inside c
  have htI : t ∈ I := ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
  have hL := A.toBranches.ratio_transport w ha hb c.l_mem ha c.ab c.la hτ hl
  have hR := A.toBranches.ratio_transport w ha hb hb c.r_mem c.ab c.br hτ hr
  have image_kept (l r : ℝ) (hl : l ∈ I) (hr : r ∈ I)
      (h : l ≤ r) (hc : Icc l r ⊆ RootImage A.toBranches) (x : ℝ)
      (hx : x ∈ Icc (min (A.toBranches.word w l) (A.toBranches.word w r)) (max (A.toBranches.word w l) (A.toBranches.word w r))) :
      x ∈ A.stage (w.length+1) := by
    have hsub : Icc l r ⊆ I := fun z hz => ⟨hl.1.trans hz.1,hz.2.trans hr.2⟩
    have hcont := (A.toBranches.word_cont w).mono hsub
    have hp : ∃ y ∈ Icc l r, A.toBranches.word w y=x := by
      rcases le_total (A.toBranches.word w l) (A.toBranches.word w r) with ho | ho
      · rw [min_eq_left ho,max_eq_right ho] at hx
        exact intermediate_value_Icc h hcont hx
      · rw [min_eq_right ho,max_eq_left ho] at hx
        exact intermediate_value_Icc' h hcont hx
    obtain ⟨y,hy,rfl⟩ := hp
    exact A.prefix_stage w 1 (A.root_stage (hc hy))
  have image_removed (x : ℝ)
      (hx : x ∈ Ioo (min (A.toBranches.word w c.a) (A.toBranches.word w c.b)) (max (A.toBranches.word w c.a) (A.toBranches.word w c.b))) :
      x ∉ A.stage (w.length+1) := by
    have hsub : Icc c.a c.b ⊆ I := fun z hz => ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
    have hcont := (A.toBranches.word_cont w).mono hsub
    have hp : ∃ y ∈ Icc c.a c.b, A.toBranches.word w y=x := by
      rcases le_total (A.toBranches.word w c.a) (A.toBranches.word w c.b) with ho | ho
      · rw [min_eq_left ho,max_eq_right ho] at hx
        exact intermediate_value_Icc c.ab.le hcont ⟨hx.1.le,hx.2.le⟩
      · rw [min_eq_right ho,max_eq_left ho] at hx
        exact intermediate_value_Icc' c.ab.le hcont ⟨hx.1.le,hx.2.le⟩
    obtain ⟨y,hy,he⟩ := hp
    have hy' : y ∈ Ioo c.a c.b := by
      constructor
      · apply lt_of_le_of_ne hy.1
        intro h
        have hh : x = A.toBranches.word w c.a := by rw [h]; exact he.symm
        rw [hh] at hx
        rcases le_total (A.toBranches.word w c.a) (A.toBranches.word w c.b) with ho | ho
        · rw [min_eq_left ho] at hx; exact (lt_irrefl _ hx.1)
        · rw [max_eq_left ho] at hx; exact (lt_irrefl _ hx.2)
      · apply lt_of_le_of_ne hy.2
        intro h
        have hh : x = A.toBranches.word w c.b := by rw [← h]; exact he.symm
        rw [hh] at hx
        rcases le_total (A.toBranches.word w c.a) (A.toBranches.word w c.b) with ho | ho
        · rw [max_eq_right ho] at hx; exact (lt_irrefl _ hx.2)
        · rw [min_eq_right ho] at hx; exact (lt_irrefl _ hx.1)
    rw [← he]
    exact A.prefix_removed w (hsub hy) (c.gap y hy')
  rcases A.toBranches.word_orient w with hm | hm
  · have hla := hm c.l_mem ha c.la
    have hab := hm ha hb c.ab
    have hbr := hm hb c.r_mem c.br
    have hat := hm ha htI ht.1
    have htb := hm htI hb ht.2
    refine ⟨⟨A.toBranches.word w c.l,A.toBranches.word w c.a,A.toBranches.word w c.b,A.toBranches.word w c.r,
      A.toBranches.word_maps w c.l_mem,A.toBranches.word_maps w c.r_mem,hab,
      A.prefix_limit w (A.root_endpoint_limit c.a_end),A.prefix_limit w (A.root_endpoint_limit c.b_end),?_,?_,?_⟩,
      ⟨hat,htb⟩,?_,?_⟩
    · intro x hx
      apply image_kept c.l c.a c.l_mem ha c.la.le c.left_cover x
      rwa [min_eq_left hla.le,max_eq_right hla.le]
    · intro x hx
      apply image_kept c.b c.r hb c.r_mem c.br.le c.right_cover x
      rwa [min_eq_left hbr.le,max_eq_right hbr.le]
    · intro x hx
      apply image_removed x
      rwa [min_eq_left hab.le,max_eq_right hab.le]
    · simpa only [abs_of_pos (sub_pos.mpr hab),abs_of_pos (sub_pos.mpr hla)] using hL
    · simpa only [abs_of_pos (sub_pos.mpr hab),abs_of_pos (sub_pos.mpr hbr)] using hR
  · have hla := hm c.l_mem ha c.la
    have hab := hm ha hb c.ab
    have hbr := hm hb c.r_mem c.br
    have hat := hm ha htI ht.1
    have htb := hm htI hb ht.2
    refine ⟨⟨A.toBranches.word w c.r,A.toBranches.word w c.b,A.toBranches.word w c.a,A.toBranches.word w c.l,
      A.toBranches.word_maps w c.r_mem,A.toBranches.word_maps w c.l_mem,hab,
      A.prefix_limit w (A.root_endpoint_limit c.b_end),A.prefix_limit w (A.root_endpoint_limit c.a_end),?_,?_,?_⟩,
      ⟨htb,hat⟩,?_,?_⟩
    · intro x hx
      apply image_kept c.b c.r hb c.r_mem c.br.le c.right_cover x
      rwa [min_eq_right hbr.le,max_eq_left hbr.le]
    · intro x hx
      apply image_kept c.l c.a c.l_mem ha c.la.le c.left_cover x
      rwa [min_eq_right hla.le,max_eq_left hla.le]
    · intro x hx
      apply image_removed x
      rwa [min_eq_right hab.le,max_eq_left hab.le]
    · simpa only [abs_of_neg (sub_neg.mpr hab),abs_of_neg (sub_neg.mpr hbr),neg_sub] using hR
    · simpa only [abs_of_neg (sub_neg.mpr hab),abs_of_neg (sub_neg.mpr hla),neg_sub] using hL

/-- Thickness of the actual invariant set of a finite inverse-branch
system. All scales are controlled by one first-level ratio and the
uniform distortion bound, with no global gap ordering. -/
theorem finite_branch_thick (τ : ℝ) (hτ : 0 ≤ τ)
    (hcuts : ∀ t ∈ I, t ∉ RootImage A.toBranches → ∃ c : Cut A.toBranches, t ∈ Ioo c.a c.b ∧
      τ*(c.b-c.a) ≤ c.a-c.l ∧ τ*(c.b-c.a) ≤ c.r-c.b) :
    Thick A.frame (τ/A.toBranches.D) := by
  classical
  apply RankedBridges.thick_of_ranked (stage := A.stage) (fun h => A.stage_nested h)
    (τ/A.toBranches.D) (div_nonneg hτ (Real.exp_pos _).le)
  intro g
  let x := (g.left+g.right)/2
  have hxl : g.left<x := by dsimp [x]; linarith [g.lt]
  have hxr : x<g.right := by dsimp [x]; linarith [g.lt]
  have hnot : x ∉ A.limitSet := fun h => g.empty x h ⟨hxl,hxr⟩
  have hfail : ∃ n, x ∉ A.stage n := by
    by_contra! h
    exact hnot (mem_iInter.mpr h)
  have hstart : x ∈ A.stage 0 := by
    rw [A.stage_zero]
    exact ⟨(A.frame.bounded g.left_mem).1.trans hxl.le,hxr.le.trans (A.frame.bounded g.right_mem).2⟩
  let m := Nat.find hfail
  have hm : x ∉ A.stage m := Nat.find_spec hfail
  have hmpos : m≠0 := fun h => hm (h.symm ▸ hstart)
  obtain ⟨n,hn⟩ : ∃ n, m=n+1 := ⟨m-1,by omega⟩
  have hprev : x ∈ A.stage n := by
    by_contra hx
    have hh := Nat.find_min' hfail hx
    change m ≤ n at hh
    omega
  obtain ⟨w,hw,t,ht,he⟩ := (A.mem_stage _ _).mp hprev
  have htroot : t ∉ RootImage A.toBranches := by
    intro ht'
    have h := A.prefix_stage w 1 (A.root_stage ht')
    rw [hw,he,← hn] at h
    exact hm h
  obtain ⟨c,hc,hcl,hcr⟩ := hcuts t ht htroot
  obtain ⟨C,hC,hL,hR⟩ := A.image_cut w c t hc τ hτ hcl hcr
  let q : Gap A.frame := ⟨C.a,C.b,C.ab,C.a_mem,C.b_mem,fun y hy ho =>
    C.gap y ho (mem_iInter.mp hy _)⟩
  have hq : g=q := by
    by_contra hne
    rw [he] at hC
    rcases gap_order g q hne with ho | ho
    · change g.right ≤ C.a at ho; linarith [hC.1]
    · change C.b ≤ g.left at ho; linarith [hC.2]
  subst g
  exact ⟨⟨w.length+1,C.l,C.r,C.l_mem.1,C.r_mem.2,C.left_cover,C.right_cover,C.gap⟩,hL,hR⟩

end System

export System (stage mem_stage stage_zero stage_subset stage_succ
  stage_step stage_nested stage_compact limitSet limit_compact
  zero_mem one_mem endpoint_stage frame prefix_stage
  prefix_limit root_endpoint_limit root_stage root_of_longer prefix_removed
  ImageCut cut_inside image_cut finite_branch_thick)

end FiniteBranchThickness
end
