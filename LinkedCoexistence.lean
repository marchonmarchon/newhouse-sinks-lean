import LinkedSinks
import JointRegularity
import ParameterInterval

/-!
# Residual coexistence on a smooth folded horseshoe

The strict thickness product gives contacts throughout the parameter
interval. Two independent finite prefixes, separated by arbitrary padding,
give a genuine attracting orbit at a nearby parameter, of any sufficiently
large prescribed least period. Persistence of each marked sink and Baire
category give coexistence *for a single parameter* in a dense Gδ.

This is a parameter-space result. It does not give an open set in the full
space of diffeomorphisms.
-/
noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts
open ClassicalNewhouse1996 Newhouse

theorem small_prefix {S : System} {x : ℝ} (hx : x ∈ K S) {V : Set ℝ} (hV : V ∈ 𝓝 x) :
    ∃ w : List Bool, ∀ v, S.toBranches.word (w ++ v) (1/2) ∈ V := by
  obtain ⟨n,p,hp,hsub⟩ := S.presentation.small_box S.vanishing_mesh hx hV
  obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
  exact ⟨w,fun v => hsub (S.cyl_nested w v (S.word_in_cylinder _ (inside half)))⟩

/-- Two disjoint pieces of a finite itinerary prescribe the location of
the center parameter to arbitrary accuracy, independently of the padding. -/
theorem all_lengths {d : ℝ} (hd : d ∈ Icc (-1:ℝ) 1) {V : Set ℝ} (hV : V ∈ 𝓝 d) :
    ∀ᶠ n : ℕ in atTop, ∃ w : List Bool, w.length+1 = n ∧ center w ∈ V := by
  obtain ⟨x,hx,y,hy,rfl⟩ := linked hd
  have hpre : (fun p : Plane => p.1-p.2) ⁻¹' V ∈ 𝓝 (x,y) :=
    (continuous_fst.sub continuous_snd).continuousAt hV
  obtain ⟨U,hU,W,hW,hsub⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨a,ha⟩ := small_prefix hx hU
  obtain ⟨b,hb⟩ := small_prefix hy hW
  filter_upwards [eventually_ge_atTop (a.length+b.length+1)] with n hn
  let c := List.replicate (n-(a.length+b.length+1)) false
  refine ⟨b ++ (c ++ a.reverse),?_,?_⟩
  · simp only [List.length_append,List.length_reverse,c,List.length_replicate]
    omega
  · unfold center
    apply hsub (a := (thirds.toBranches.word (b ++ (c ++ a.reverse)).reverse (1/2),
                      fifths.toBranches.word (b ++ (c ++ a.reverse)) (1/2)))
    refine ⟨?_,hb _⟩
    rw [List.reverse_append,List.reverse_append,List.reverse_reverse,List.append_assoc]
    exact ha _

theorem state : StateC1 (fun d => ⇑(family d)) := StateC1.of_joint smooth_family

theorem square_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

/-- Every sufficiently large least period has a nonempty open window in V. -/
theorem windows {d : ℝ} (hd : d ∈ Icc (-1:ℝ) 1) {V : Set ℝ} (hV : V ∈ 𝓝 d) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ V ∧
      ∀ t ∈ Ioo a b, n ∈ sinkPeriods square (family t) := by
  filter_upwards [all_lengths hd (interior_mem_nhds.mpr hV)] with n hn
  obtain ⟨w,rfl,hw⟩ := hn
  have h := inter_mem (mem_interior_iff_mem_nhds.mp hw)
    ((state.isOpen_sinkPeriod square_open (w.length+1)).mem_nhds (center_sink w))
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact ⟨a,b,hab.1.trans hab.2,fun _ ht => (hsub ht).1,fun _ ht => (hsub ht).2⟩

/-- No assumptions on returns, persistence, or density are needed. -/
theorem coexistence :
    Coexistence (fun d : Ioo (-1:ℝ) 1 => ⇑(family d.val)) square := by
  have hi : IsOpen (Ioo (-1:ℝ) 1) := isOpen_Ioo
  letI : BaireSpace (Ioo (-1:ℝ) 1) := hi.baireSpace
  refine coexistence_of_birth (state.reparametrize continuous_subtype_val)
    square_open univ dense_univ ?_
  intro t _ V hV ht N
  have hnear := (hi.isOpenMap_subtype_val V hV).mem_nhds
    (show t.val ∈ Subtype.val '' V from ⟨t,ht,rfl⟩)
  have ht' : t.val ∈ Icc (-1:ℝ) 1 := ⟨t.property.1.le,t.property.2.le⟩
  obtain ⟨n,⟨w,rfl,q,hq,he⟩,hn⟩ :=
    ((all_lengths ht' hnear).and (eventually_gt_atTop N)).exists
  exact ⟨q,hq,_,he.symm ▸ center_sink w,hn⟩


end LinkedHorseshoe
