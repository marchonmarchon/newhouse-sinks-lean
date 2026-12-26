import ChartBaire
import LiftedBirth
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

variable {U : Set (Maps r E M)} {G : U → CrDiffeo r E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hK : K ⊆ c.target) (hk : IsCompact K)

/-- Lifted closing along the space of changes supported in K, with the
base map arbitrary and the parameter confined to the preimage of U. -/
theorem birth_along_action (hr : 1 ≤ r) (ho : IsOpen U) (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t)) (hin : closure V ⊆ interior K)
    (f : Maps r E M) {A : Set ↥(Support r K)} (hA : IsOpen A)
    (π : A → U) (hπ : ∀ t : A, (π t).val = action hc hK hk f t.val)
    (p : A) (D : PassData (G (π p)) V) {W : Set A} (hW : IsOpen W) (hwp : p ∈ W) :
    ∀ᶠ n : ℕ in atTop, ∃ s ∈ W, n+1 ∈ sinkPeriods V (G (π s)) := by
  have hq : D.q ∈ interior K := hin (mem_closure_of_tendsto D.entry
    (Eventually.of_forall fun n => D.loc n 0 (Nat.zero_le _)))
  obtain ⟨χ, a, hZ, hb, ha, hs⟩ := D.chart_shift_in hr hc (hp (π p)).inside
    (hK (interior_subset hq)) (mem_interior_iff_mem_nhds.mp hq)
  have hv : IsOpen (V ∩ (⇑(G (π p))) ⁻¹' c.target) :=
    (hp (π p)).opened.inter (c.open_target.preimage (G (π p)).homeo.continuous)
  filter_upwards [hs, ha.eventually (Lift.realize hZ ho hg hp (π p) (W := univ) univ_mem),
    ha.eventually (action_post hc hK hk f hA p hW hwp hZ hb)] with n hn he ht
  obtain ⟨s, _, hse, heq⟩ := he
  obtain ⟨t, htw, hte⟩ := ht
  have he' : π t = s := Subtype.ext (by rw [hse,hπ,hπ,hte])
  refine ⟨t, htw, ?_⟩
  rw [he']
  have hcont : Continuous (shift χ (a n) ∘ G (π p)) :=
    (smooth_shift χ).continuous.comp (continuous_const.prodMk (G (π p)).homeo.continuous)
  obtain ⟨hx, hper⟩ := replace_germ hv heq hcont hn.1
  exact ⟨D.x n, ⟨fun _ hy => (hx.1 hy).1, hx.2⟩, hper.trans hn.2⟩

/-- It suffices to know that the supported coordinate changes are Baire.
Through every individual map we take their open preimage, prove
coexistence there, then map the witnesses back to the original space. -/
theorem of_supported_passes (hr : 1 ≤ r) (ho : IsOpen U) (hne : U.Nonempty)
    (hg : Continuous G) (hp : ∀ t : U, Patch c V t.val (G t))
    (hin : closure V ⊆ interior K) (hkt : K ⊆ c.target) (hkc : IsCompact K)
    (hpass : ∀ t : U, Nonempty (PassData (G t) V)) : Conclusion r E M := by
  let f₀ : U := ⟨hne.choose, hne.choose_spec⟩
  have chart := (hp f₀).chart
  have hv := (hp f₀).opened
  have hstate := (CrDiffeo.stateC1 hr).reparametrize hg
  let S := fun t : U => sinkPeriods V (G t)
  let R := largePeriodRegion S
  have hR : ∀ N, IsOpen (R N) := large_period_region_open S (hstate.isOpen_sinkPeriod hv)
  have hd : Dense (⋂ N, R N) := by
    intro f
    apply _root_.mem_closure_iff.mpr
    intro Z hZ hf
    let a := action chart hkt hkc f.val
    have ha : Continuous a := continuous_action chart hkt hkc f.val
    let A := a ⁻¹' U
    have hA : IsOpen A := ho.preimage ha
    let π : A → U := fun x => ⟨a x.val,x.property⟩
    have hπ : Continuous π := (ha.comp continuous_subtype_val).subtype_mk (fun x => x.property)
    letI : BaireSpace (Support r K) := support_baire hr K
    letI : BaireSpace A := hA.baireSpace
    have hbase : a (unitChange r K) = f.val := action_unit chart hkt hkc f.val
    let p : A := ⟨unitChange r K, show a (unitChange r K) ∈ U by rw [hbase]; exact f.property⟩
    have hp0 : π p = f := Subtype.ext hbase
    have hnear : (π ⁻¹' Z).Nonempty := ⟨p,show π p ∈ Z by rw [hp0]; exact hf⟩
    have hall : Coexistence (fun x : A => (⇑(G (π x)))) V := by
      refine coexistence_of_birth (hstate.reparametrize hπ) hv univ dense_univ ?_
      intro x _ W hw hx N
      obtain ⟨D⟩ := hpass (π x)
      obtain ⟨n, ⟨s,hs,hm⟩,hn⟩ := ((birth_along_action chart hkt hkc hr ho hg hp hin f.val
        hA π (fun _ => rfl) x D hw hx).and (eventually_ge_atTop N)).exists
      exact ⟨s,hs,n+1,hm,by omega⟩
    obtain ⟨W,_,_,hd',hw,_⟩ := hall
    obtain ⟨x,hx',hx⟩ := hd'.inter_open_nonempty _ (hZ.preimage hπ) hnear
    exact ⟨π x,hx',mem_iInter.mpr (hw x hx).2⟩
  refine ⟨U,ho,hne,R,hR,fun n => hd.mono (iInter_subset R n),hd,?_⟩
  intro t ht
  apply (hp t).infinite (hstate.diff t)
  exact infinite_orbits_of_unbounded_periods V (G t) (mem_iInter.mp ht)

end Newhouse.ManifoldTarget
