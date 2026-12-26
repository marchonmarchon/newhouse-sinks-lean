import LinkedTangencies

/-!
# Derivatives and finite itineraries for the smooth horseshoe

We work strictly inside the strips, where affine coordinates give the
derivative without any derivative matching argument at boundary points.
-/
noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts

abbrev J := Ioo (0:ℝ) 1
abbrev square := J ×ˢ J
theorem half : (1/2:ℝ) ∈ J := by constructor <;> norm_num
theorem inside {x : ℝ} (h : x ∈ J) : x ∈ I := ⟨h.1.le,h.2.le⟩

theorem branch_maps (S : System) (b : Bool) {x : ℝ} (hx : x ∈ J) :
    S.toBranches.f b x ∈ J :=
  ⟨(S.toBranches.maps b zero_mem).1.trans_lt
    (S.toBranches.word_strict [b] zero_mem (inside hx) hx.1),
   (S.toBranches.word_strict [b] (inside hx) one_mem hx.2).trans_le
    (S.toBranches.maps b one_mem).2⟩

theorem word_maps (S : System) (w : List Bool) {x : ℝ} (hx : x ∈ J) :
    S.toBranches.word w x ∈ J := by
  induction w with
  | nil => exact hx
  | cons b w ih => exact branch_maps S b ih

def linear (n : ℕ) := QuadraticBirth.diagonal ((1/3)^n) ((5/2)^n)

theorem strip_derivative (d : ℝ) (b : Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    HasFDerivAt (⇑(family d)) (linear 1) (x,fifths.toBranches.f b y) := by
  let p : Plane := (x,fifths.toBranches.f b y)
  let c := if b then (3/5:ℝ) else 0
  let v : Plane → ℝ := fun z => (5/2)*(z.2-c)
  have hv : v p = y := by
    change 5/2*((if b then 3/5 else 0)+2/5*y-c) = y
    unfold c
    ring
  have h₁ : ∀ᶠ z : Plane in 𝓝 p, z.1 ∈ J := continuous_fst.continuousAt
    (isOpen_Ioo.mem_nhds hx)
  have h₂ : ∀ᶠ z : Plane in 𝓝 p, v z ∈ J :=
    (show Continuous v by unfold v; fun_prop).continuousAt
      (isOpen_Ioo.mem_nhds (hv.symm ▸ hy : v p ∈ J))
  let k : Plane := (if b then 2/3 else 0,-(5/2)*c)
  apply ((linear 1).hasFDerivAt.const_add k).congr_of_eventuallyEq
  filter_upwards [h₁,h₂] with z hz ht
  have he : fifths.toBranches.f b (v z) = z.2 := by
    change c + 2/5*(5/2*(z.2-c)) = z.2
    ring
  have hf := (strips d).strip b z.1 (v z) (inside hz) (inside ht)
  rw [he] at hf
  refine hf.trans ?_
  change ((if b then 2/3 else 0)+1/3*z.1,5/2*(z.2-c)) =
    ((if b then 2/3 else 0)+(1/3:ℝ)^1*z.1,-(5/2)*c+(5/2:ℝ)^1*z.2)
  apply Prod.ext <;> dsimp <;> ring

def gateD : Plane →L[ℝ] Plane :=
  (-((5/6:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem gate_derivative (d : ℝ) {x : ℝ} (hx : x ∈ J) :
    HasFDerivAt (⇑(family d)) gateD (x,1/2) := by
  let p : Plane := (x,1/2)
  let A := (5/6:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let v : Plane → ℝ := fun z => A z - 5/12
  have hv : HasFDerivAt v A p := A.hasFDerivAt.sub_const _
  have he : v p = 0 := by change (5/6:ℝ)*(1/2)-5/12 = 0; norm_num
  have hs : HasFDerivAt (fun z => v z ^ 2) (0 : Plane →L[ℝ] ℝ) p := by
    simpa only [he,zero_smul,zero_add,pow_two,Pi.mul_apply,Pi.mul_def] using (hv.mul hv)
  have hh := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sub_const d).add hs
  rw [add_zero] at hh
  have h₁ : ∀ᶠ z : Plane in 𝓝 p, z.1 ∈ J := continuous_fst.continuousAt
    (isOpen_Ioo.mem_nhds hx)
  have h₂ : ∀ᶠ z : Plane in 𝓝 p, |v z| < 1/20 :=
    hv.continuousAt.abs.eventually (eventually_lt_nhds (by change |v p| < 1/20; rw [he]; norm_num))
  apply ((hv.const_sub (1/2)).prodMk hh).congr_of_eventuallyEq
  filter_upwards [h₁,h₂] with z hz ht
  have H := gate d z.1 (v z) (inside hz) ht.le
  have hy : 1/2+6*v z/5 = z.2 := by
    change 1/2+6*(5/6*z.2-5/12)/5 = z.2
    ring
  rw [hy] at H
  exact H

theorem itinerary (d : ℝ) (w : List Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    let F : Plane → Plane := family d
    let p := (x,fifths.toBranches.word w y)
    F^[w.length] p = (thirds.toBranches.word w.reverse x,y) ∧
    HasFDerivAt (F^[w.length]) (linear w.length) p ∧
    ∀ j < w.length, F^[j] p ∈ square ∧ (F^[j] p).2 ≠ 1/2 := by
  induction w generalizing x with
  | nil =>
    have hl : linear 0 = ContinuousLinearMap.id ℝ Plane := by
      ext <;> simp [linear,QuadraticBirth.diagonal]
    refine ⟨rfl,?_,fun j hj => by simp at hj⟩
    rw [List.length_nil,hl]
    exact hasFDerivAt_id _
  | cons b w ih =>
    have hw := word_maps fifths w hy
    have hf := (strips d).strip b x _ (inside hx) (inside hw)
    have hg := strip_derivative d b hx hw
    obtain ⟨hval,hd,hvis⟩ := ih (branch_maps thirds b hx)
    dsimp only [List.length_cons,Branches.word]
    refine ⟨?_,?_,?_⟩
    · rw [iterate_succ_apply,hf]
      rw [List.reverse_cons,Branches.word_append]
      exact hval
    · rw [iterate_succ]
      have he : (linear w.length).comp (linear 1) = linear (w.length+1) := by
        ext <;> simp [linear,QuadraticBirth.diagonal,pow_succ]
      rw [← he]
      apply HasFDerivAt.comp _ _ hg
      rw [hf]
      exact hd
    · intro j hj
      cases j with
      | zero =>
        refine ⟨⟨hx,branch_maps fifths b hw⟩,?_⟩
        change (if b then 3/5 else 0)+2/5*fifths.toBranches.word w y ≠ 1/2
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith [hw.1,hw.2]
      | succ j =>
        rw [iterate_succ_apply,hf]
        exact hvis j (Nat.lt_of_succ_lt_succ hj)

end LinkedHorseshoe
