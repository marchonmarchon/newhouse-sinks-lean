import CompactManifold
import ProtectedBirth

/-!
# Sufficient local data for the manifold conclusion

An input family occupies an open region of the chartwise Cʳ topology.
We require one chart, a Baire hypothesis, a supply of separated passes
and a local extension property. Extension is only tested on maps that
agree with the model off the chosen landing zone, and only their
restrictions to the working region have to be realized.
-/
noncomputable section
open Function Set Filter Topology ClassicalNewhouse1996
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r : ℕ}

theorem replace_germ {F G : E → E} {V : Set E} (ho : IsOpen V)
    (he : EqOn G F V) (hf : Continuous F) {p : E} (hs : LocalSink V F p) :
    LocalSink V G p ∧ minimalPeriod G p = minimalPeriod F p := by
  have hagree (j : ℕ) : G^[j] =ᶠ[𝓝 p] F^[j] := by
    induction j with
    | zero => exact EventuallyEq.rfl
    | succ j ih =>
      have hnear := ((hf.iterate j).tendsto p).eventually (ho.mem_nhds (hs.1 ⟨j,rfl⟩))
      filter_upwards [ih,hnear] with y hy hv
      rw [iterate_succ_apply',iterate_succ_apply',hy,he hv]
  have hp (j : ℕ) := (hagree j).self_of_nhds
  have hper (j : ℕ) : IsPeriodicPt G j p ↔ IsPeriodicPt F j p := by
    change G^[j] p = p ↔ F^[j] p = p
    rw [hp]
  refine ⟨?_,minimalPeriod_eq_minimalPeriod_iff.mpr hper⟩
  obtain ⟨hl,n,e,o,z,L,hn,rfl,hfix,hd,hL⟩ := hs
  refine ⟨?_,n,e,o,z,L,hn,rfl,(hper n).mpr hfix,?_,hL⟩
  · rintro _ ⟨j,rfl⟩
    exact hl ⟨j,(hp j).symm⟩
  · apply hd.congr_of_eventuallyEq
    have hu : Continuous (fun w => o+e.symm w) := continuous_const.add e.symm.continuous
    filter_upwards [(hu.tendsto z).eventually (hagree n)] with w hw
    change G^[n] (o+e.symm w) = F^[n] (o+e.symm w) at hw
    simp only [chartReturn,hw]

/-- The normal and direction refer to the large rank-one part of the
derivative along the pass, prior to the final step. -/
structure PassData (F : CrDiffeo r E) (V : Set E) where
  q : E
  w : E
  u : E
  m : E →L[ℝ] ℝ
  x : ℕ → E
  O : Set E
  opened : IsOpen O
  inside : q ∈ O
  entry : Tendsto x atTop (𝓝 q)
  exit : Tendsto (fun n => (⇑F)^[n] (x n)) atTop (𝓝 w)
  loc : ∀ n j, j ≤ n → (⇑F)^[j] (x n) ∈ V
  miss : ∀ n j, 0 < j → j ≤ n → (⇑F)^[j] (x n) ∉ O
  profile : RankProfile (passJac F x) m u
  dual : ∃ (e : E) (d : E →L[ℝ] ℝ), m e = 1 ∧ d u = 1
  contact : F w = q
  tangent : m (fderiv ℝ (⇑F) w u) = 0

variable [FiniteDimensional ℝ E]

theorem of_passes {U : Set (Maps r E M)} [BaireSpace U] (hr : 1 ≤ r)
    (ho : IsOpen U) (hne : U.Nonempty) {c : OpenPartialHomeomorph M E} {V : Set E}
    (G : U → CrDiffeo r E) (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t))
    {T : Set U} (ht : Dense T)
    (hpass : ∀ t ∈ T, ∃ D : PassData (G t) V,
      ∀ W ∈ 𝓝 t, ∀ᶠ g : CrDiffeo r E in 𝓝 (G t), (∀ z, G t z ∉ D.O → g z = G t z) →
        ∃ s ∈ W, EqOn (⇑(G s)) (⇑g) V) : Conclusion r E M := by
  have hstate := (CrDiffeo.stateC1 hr).reparametrize hg
  have hv := (hp (⟨hne.choose,hne.choose_spec⟩ : U)).opened
  apply of_chart ho hne hstate.diff hp
  refine coexistence_of_birth hstate hv T ht ?_
  intro t hmem W hW htw N
  obtain ⟨D,hD⟩ := hpass t hmem
  obtain ⟨g,hg',hs⟩ := protected_birth hr D.opened D.inside D.entry D.exit D.loc D.miss
    D.profile D.dual D.contact D.tangent
  obtain ⟨n,⟨⟨he,hx,hper⟩,hl⟩,hn⟩ :=
    ((hs.and (hg'.eventually (hD W (hW.mem_nhds htw)))).and (eventually_ge_atTop N)).exists
  obtain ⟨s,hws,heq⟩ := hl he
  obtain ⟨hy,hy'⟩ := replace_germ hv heq (g n).homeo.continuous hx
  exact ⟨s,hws,n+1,⟨D.x n,hy,hy'.trans hper⟩,by omega⟩

end Newhouse.ManifoldTarget
