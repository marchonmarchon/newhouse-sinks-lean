import LinkedLoops
import DiffeoBaire

/-!
# Diffeomorphisms with the two affine strips prescribed

The restrictions on the strips are closed equalities in the forward
compact-open Cʳ topology. The resulting subspace is Baire for r ≥ 1.
Every finite itinerary in the open strips has the same derivative
for every map in this subspace.
-/

noncomputable section
namespace LinkedHorseshoe
open Newhouse QuadraticBirth Set Function Filter Topology BoundedDistortion
  DynamicalCantor DynamicalContacts

def fixedStrips (r : ℕ) : Set (CrDiffeo r Plane) :=
  {F | ∀ (b : Bool) (x y : ℝ), x ∈ I → y ∈ I →
    F (x, fifths.toBranches.f b y) = (thirds.toBranches.f b x, y)}

theorem curve_mem (r : ℕ) (d : ℝ) : curve r d ∈ fixedStrips r :=
  (strips d).strip

private theorem fixed_strip_derivative {r : ℕ} {F : CrDiffeo r Plane}
    (hF : F ∈ fixedStrips r) (b : Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    HasFDerivAt (⇑F) (linear 1) (x, fifths.toBranches.f b y) := by
  let p : Plane := (x, fifths.toBranches.f b y)
  let c := if b then (3/5:ℝ) else 0
  let v : Plane → ℝ := fun z => (5/2)*(z.2-c)
  have hv : v p = y := by
    change 5/2*((if b then 3/5 else 0)+2/5*y-c) = y
    unfold c
    ring
  have h₁ : ∀ᶠ z : Plane in 𝓝 p, z.1 ∈ J :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hx)
  have h₂ : ∀ᶠ z : Plane in 𝓝 p, v z ∈ J :=
    (show Continuous v by unfold v; fun_prop).continuousAt
      (isOpen_Ioo.mem_nhds (hv.symm ▸ hy : v p ∈ J))
  apply (strip_derivative 0 b hx hy).congr_of_eventuallyEq
  filter_upwards [h₁, h₂] with z hz ht
  have he : fifths.toBranches.f b (v z) = z.2 := by
    change c + 2/5*(5/2*(z.2-c)) = z.2
    ring
  have h := (hF b z.1 (v z) (inside hz) (inside ht)).trans
    ((strips 0).strip b z.1 (v z) (inside hz) (inside ht)).symm
  rwa [he] at h

theorem strip_itinerary {r : ℕ} {F : CrDiffeo r Plane} (hF : F ∈ fixedStrips r)
    (w : List Bool) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    let p := (x, fifths.toBranches.word w y)
    (⇑F)^[w.length] p = (thirds.toBranches.word w.reverse x, y) ∧
    HasFDerivAt ((⇑F)^[w.length]) (linear w.length) p ∧
    ∀ j < w.length, (⇑F)^[j] p ∈ square ∧ ((⇑F)^[j+1] p).1 ∉ Ioo (1/3:ℝ) (2/3) := by
  induction w generalizing x with
  | nil =>
    have hl : linear 0 = ContinuousLinearMap.id ℝ Plane := by
      ext <;> simp [linear, QuadraticBirth.diagonal]
    refine ⟨rfl, ?_, fun j hj => by simp at hj⟩
    rw [List.length_nil, hl]
    exact hasFDerivAt_id _
  | cons b w ih =>
    have hw := word_maps fifths w hy
    have hf := hF b x _ (inside hx) (inside hw)
    have hg := fixed_strip_derivative hF b hx hw
    obtain ⟨hval, hd, hvis⟩ := ih (branch_maps thirds b hx)
    dsimp only [List.length_cons, Branches.word]
    refine ⟨?_, ?_, ?_⟩
    · rw [iterate_succ_apply, hf, List.reverse_cons, Branches.word_append]
      exact hval
    · rw [iterate_succ]
      have he : (linear w.length).comp (linear 1) = linear (w.length+1) := by
        ext <;> simp [linear, QuadraticBirth.diagonal, pow_succ]
      rw [← he]
      apply HasFDerivAt.comp _ _ hg
      rw [hf]
      exact hd
    · intro j hj
      cases j with
      | zero =>
        refine ⟨⟨hx, branch_maps fifths b hw⟩, ?_⟩
        rw [iterate_one, hf]
        change (if b then 2/3 else 0)+1/3*x ∉ Ioo (1/3:ℝ) (2/3)
        rintro ⟨hl, hu⟩
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl hu <;>
          linarith [hx.1, hx.2]
      | succ j =>
        rw [iterate_succ_apply, hf, iterate_succ_apply _ (j+1), hf]
        exact hvis j (Nat.lt_of_succ_lt_succ hj)


/-- Equalities on the two strips are closed conditions. -/
theorem fixed_closed (r : ℕ) : IsClosed (fixedStrips r) := by
  have he : fixedStrips r = ⋂ (b : Bool) (x : ℝ) (y : ℝ) (_ : x ∈ I) (_ : y ∈ I),
      {F : CrDiffeo r Plane | F (x, fifths.toBranches.f b y) = (thirds.toBranches.f b x, y)} := by
    ext F
    simp only [fixedStrips, mem_setOf_eq, mem_iInter]
  rw [he]
  refine isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact CrDiffeo.continuous_eval.comp (continuous_id.prodMk continuous_const)

open TopologicalSpace in
/-- Restrict a Gδ embedding to a closed subspace, using the closure
of the restricted image to recover density. -/
theorem closed_subspace_baire {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace Y] {e : X → Y} (he : Topology.IsEmbedding e)
    (hG : IsGδ (range e)) {S : Set X} (hS : IsClosed S) : BaireSpace S := by
  let f : S → Y := e ∘ Subtype.val
  let g : S → closure (range f) :=
    fun x => ⟨f x, subset_closure (mem_range_self x)⟩
  have hg : Topology.IsEmbedding g :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (he.comp Topology.IsEmbedding.subtypeVal)
  have hd : DenseRange g :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  have hr : range g = Subtype.val ⁻¹' range e := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, hx⟩
      have hz : e x ∈ closure (range f) := hx.symm ▸ z.property
      have hm : x ∈ S := by
        rw [← hS.closure_eq, he.closure_eq_preimage_closure_image]
        simpa only [f, range_comp, Subtype.range_val, mem_preimage] using hz
      exact ⟨⟨x, hm⟩, Subtype.ext hx⟩
  have hG' : IsGδ (range g) := by
    rw [hr]
    exact isGδ_induced continuous_subtype_val hG
  haveI : IsCompletelyMetrizableSpace (closure (range f)) :=
    isClosed_closure.isCompletelyMetrizableSpace
  haveI : BaireSpace (range g) := hG'.baireSpace_of_dense hd
  exact hg.toHomeomorph.symm.baireSpace

open TopologicalSpace in
theorem fixed_baire {r : ℕ} (hr : 1 ≤ r) : BaireSpace (fixedStrips r) := by
  haveI : IsCompletelyMetrizableSpace (CrDiffeo.JetSpace r Plane) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := CrDiffeo.JetSpace r Plane)
  haveI : IsCompletelyMetrizableSpace (CrDiffeo.Limits r Plane) :=
    isClosed_closure.isCompletelyMetrizableSpace
  exact closed_subspace_baire CrDiffeo.embedding_embed
    (CrDiffeo.isGδ_range_embed hr) (fixed_closed r)

end LinkedHorseshoe
