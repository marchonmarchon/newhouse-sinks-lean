import ReturnUnfolding
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A one-parameter interval from a strict geometric test at one parameter

The strict product and interleaving are checked at one parameter. The
chart distortion and endpoint continuity extend them locally. The
transversality and local return hypotheses are still hypotheses on
contacts of the family.
-/
noncomputable section
open Set Filter Topology ClassicalNewhouse1996
open RussianRescaling2008 LeafTangencies NewhouseGap HolonomyThickness
namespace Newhouse

variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem StateC1.reparametrize {F : P → X → X} (hf : StateC1 F)
    {f : Q → P} (hc : Continuous f) : StateC1 (fun q => F (f q)) := by
  have ht : Continuous (fun z : Q × X => (f z.1,z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact ⟨hf.joint.comp ht,fun _ => hf.diff _,hf.deriv.comp ht⟩

variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace A] [TopologicalSpace B]
  {F : ℝ → Phase E → Phase E} {U : Set (Phase E)}

theorem interval_of_contacts (hf : StateC1 F) (ho : IsOpen U)
    (L : LeafChart ℝ A B) (G : Set (A × B)) (hG : Dense G)
    (hl : ∀ p, Continuous (L.difference p))
    (hc : ∀ l, Continuous (fun p => L.difference p l))
    (hx : L.LocalCrossing)
    (hraw : ∀ t l, l ∈ G → L.difference t l = 0 →
      Nonempty (Unfolding F U (fun p => L.difference p l) t))
    (p : ℝ) (hnear : ∀ᶠ q in 𝓝 p, ∃ l, L.difference q l = 0) :
    ∃ a b : ℝ, a < p ∧ p < b ∧ Coexistence (fun q : Ioo a b => F q.val) U := by
  obtain ⟨a,b,hp,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have hi : IsOpen (Ioo a b) := isOpen_Ioo
  letI : BaireSpace (Ioo a b) := hi.baireSpace
  let T := {t : Ioo a b | t.val ∈ L.goodParameters G}
  have hd : Dense T := by
    apply dense_iff_inter_open.mpr
    intro W hW hn
    obtain ⟨w,hw⟩ := hn
    have hc' := L.mem_closure_good_parameters G hG hl hc hx w.val (hab w.property)
    obtain ⟨_,⟨t,ht,rfl⟩,htg⟩ := mem_closure_iff.mp hc' _ (hi.isOpenMap_subtype_val W hW)
      ⟨w,hw,rfl⟩
    exact ⟨t,ht,htg⟩
  refine ⟨a,b,hp.1,hp.2,coexistence_of_birth
    (hf.reparametrize continuous_subtype_val) ho T hd ?_⟩
  rintro t ⟨l,hg,hzero⟩ W hW ht N
  obtain ⟨D⟩ := hraw t.val l hg hzero
  obtain ⟨_,⟨q,hq,rfl⟩,m,hm,hn⟩ := D.birth (hc l) (hx t.val l hzero)
    _ (hi.isOpenMap_subtype_val W hW) ⟨t,ht,rfl⟩ N
  exact ⟨q,hq,m,hm,hn⟩

/-- A sufficient condition for a genuine open interval of residual
coexistence. All secant constants and both compact frames are explicit. -/
theorem newhouse_interval {K J : Frame} (hf : StateC1 F) (ho : IsOpen U)
    (L : LeafChart ℝ A B) (G : Set (A × B)) (hG : Dense G)
    (hl : ∀ p, Continuous (L.difference p))
    (hc : ∀ l, Continuous (fun p => L.difference p l))
    (C : ℝ → OrderedChart K) (D : ℝ → OrderedChart J)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hK : Thick K s) (hJ : Thick J t)
    (hC : ∀ p, (C p).f '' K.carrier ⊆ range (L.height p))
    (hD : ∀ p, (D p).f '' J.carrier ⊆ range (L.stableHeight p))
    (p : ℝ) (c₀ : ContinuousAt (fun q => (C q).f K.lo) p)
    (c₁ : ContinuousAt (fun q => (C q).f K.hi) p)
    (d₀ : ContinuousAt (fun q => (D q).f J.lo) p)
    (d₁ : ContinuousAt (fun q => (D q).f J.hi) p)
    (hcont : ContinuousAt (fun q => ((C q).m/(C q).M*s) * ((D q).m/(D q).M*t)) p)
    (hprod : 1 < ((C p).m/(C p).M*s) * ((D p).m/(D p).M*t))
    (h₁ : (C p).f K.lo < (D p).f J.lo) (h₂ : (D p).f J.lo < (C p).f K.hi)
    (h₃ : (C p).f K.hi < (D p).f J.hi)
    (htrans : ∀ q l, L.difference q l = 0 →
      ∃ (α : ℝ → ℝ) (d : ℝ), Continuous α ∧ α 0 = q ∧ d ≠ 0 ∧
        HasDerivAt (fun u => L.difference (α u) l) d 0)
    (hraw : ∀ q l, l ∈ G → L.difference q l = 0 →
      Nonempty (Unfolding F U (fun r => L.difference r l) q)) :
    ∃ a b : ℝ, a < p ∧ p < b ∧ Coexistence (fun q : Ioo a b => F q.val) U := by
  apply interval_of_contacts hf ho L G hG hl hc (L.crossing_of_derivative htrans) hraw p
  have hh : ∀ᶠ q in 𝓝 p, 1 ≤ ((C q).m/(C q).M*s) * ((D q).m/(D q).M*t) :=
    (hcont.eventually (lt_mem_nhds hprod)).mono fun _ h => le_of_lt h
  filter_upwards [persistent_intersection C D s t hs ht hK hJ p c₀ c₁ d₀ d₁ hh h₁ h₂ h₃]
    with q hq
  obtain ⟨x,hx,y,hy,he⟩ := hq
  obtain ⟨a,ha⟩ := hC q (show (C q).f x ∈ (C q).f '' K.carrier from ⟨x,hx,rfl⟩)
  obtain ⟨b,hb⟩ := hD q (show (D q).f y ∈ (D q).f '' J.carrier from ⟨y,hy,rfl⟩)
  exact ⟨(a,b),sub_eq_zero.mpr (ha.trans (he.trans hb.symm))⟩

end Newhouse
