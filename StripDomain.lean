import StripBirth
import GateGeometry

/-!
# A relative Newhouse theorem in a space of plane diffeomorphisms

The neighborhood below permits arbitrary Cʳ perturbations subject to the
two prescribed affine strips. No equation for the fold is imposed. The
last result proves that the ambient interior of this subspace is empty.
-/
noncomputable section
namespace LinkedHorseshoe
open Newhouse QuadraticBirth Set Function Filter Topology BoundedDistortion
  DynamicalCantor DynamicalContacts ClassicalNewhouse1996 LocalPerturbation Metric
variable {r : ℕ}

/-- The neighborhood is open in the ambient space. The residual conclusion
is on its intersection with the closed subspace of maps fixing the strips. -/
theorem strip_domain (hr : 1 ≤ r) :
    ∃ U : Set (CrDiffeo r Plane), IsOpen U ∧ curve r (1/2) ∈ U ∧
      (U ∩ fixedStrips r).Nonempty ∧
      Coexistence (fun f : ↥(U ∩ fixedStrips r) => (f.val : Plane → Plane)) square := by
  obtain ⟨U,hu,hopen,hcurve⟩ := mem_nhds_iff.mp (gate_neighborhood hr)
  have hcontact : ∀ f ∈ U, Contact f := fun _ h => hu h
  letI : BaireSpace (fixedStrips r) := fixed_baire hr
  have hs : IsOpen (Subtype.val ⁻¹' U : Set (fixedStrips r)) :=
    hopen.preimage continuous_subtype_val
  let e : ↥(U ∩ fixedStrips r) ≃ₜ ↥(Subtype.val ⁻¹' U : Set (fixedStrips r)) :=
    { toFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      invFun := fun y => ⟨y.val.val,y.property,y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  letI : BaireSpace ↥(Subtype.val ⁻¹' U : Set (fixedStrips r)) := hs.baireSpace
  letI : BaireSpace ↥(U ∩ fixedStrips r) := e.symm.baireSpace
  refine ⟨U,hopen,hcurve,⟨_,hcurve,curve_mem r (1/2)⟩,?_⟩
  refine coexistence_of_birth ((CrDiffeo.stateC1 hr).reparametrize continuous_subtype_val)
    square_open univ dense_univ ?_
  intro F _ W hW hF N
  have hw := hs.isOpenMap_subtype_val _ (e.isOpenMap _ hW)
  have hm : (e F).val ∈ Subtype.val '' (e '' W) := ⟨e F,⟨F,hF,rfl⟩,rfl⟩
  have h := strip_birth hr (e F).val (hcontact _ F.property.1) hw hm
  obtain ⟨n,⟨_,⟨_,⟨G,hg,rfl⟩,rfl⟩,hp⟩,hn⟩ := (h.and (eventually_ge_atTop N)).exists
  exact ⟨G,hg,n+1,hp,by omega⟩

lemma fixes_origin {F : CrDiffeo r Plane} (hf : F ∈ fixedStrips r) : F 0 = 0 := by
  have h := hf false 0 0 zero_mem zero_mem
  change F (0,0+2/5*0) = (0+1/3*0,0) at h
  simpa only [mul_zero,add_zero] using h

/-- Even a small translation supported near the origin breaks a strip identity. -/
theorem fixed_empty_interior (r : ℕ) : interior (fixedStrips r) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hF
  have he := fixes_origin (interior_subset hF)
  let χ : ContDiffBump (0 : Plane) := ⟨1,2,by norm_num,by norm_num⟩
  let a := fun t : ℝ => (((t,0) : Plane),(0 : Plane →L[ℝ] Plane))
  have ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (show Continuous a by unfold a; fun_prop).continuousWithinAt
  have hn := ((CrDiffeo.tendsto_perturb χ F).comp ha).eventually
    (isOpen_interior.mem_nhds hF)
  obtain ⟨t,⟨ht,hg⟩,hp⟩ := ((hn.and (ha.eventually (CrDiffeo.eventually_perturb χ F))).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  have hz := fixes_origin (interior_subset ht)
  change CrDiffeo.perturb χ F (a t) 0 = 0 at hz
  rw [hg,comp_apply,he,shift_of_mem χ _ (mem_closedBall_self χ.rIn_pos.le)] at hz
  have ht0 := congrArg Prod.fst hz
  simp [a] at ht0
  exact (ne_of_gt (show 0 < t from hp)) ht0

end LinkedHorseshoe
