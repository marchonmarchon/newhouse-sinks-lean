import ChartJets
import ChartTests

/-!
# Products, derivative evaluation and the local coordinate family
The compact tests in the definition of the manifold diffeomorphism
topology give joint continuity in the map and the evaluation point.
-/
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E F D T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace T] {r : ℕ}

theorem JetAt.prodMk {g : T → E → F} {h : T → E → D} {z : T × E}
    (hg : JetAt r g z) (hh : JetAt r h z) :
    JetAt r (fun t x => (g t x, h t x)) z := by
  refine ⟨?_,hg.eval.prodMk hh.eval,?_⟩
  · filter_upwards [hg.reg,hh.reg] with w hw hw'
    exact hw.prodMk hw'
  · intro i hi
    have hc := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F D).continuous
      |>.continuousAt.comp ((hg.jets i hi).prodMk (hh.jets i hi))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hg.reg,hh.reg] with w hw hw'
    exact iteratedFDeriv_prodMk hw hw' (Nat.cast_le.mpr hi)

theorem JetAt.derivative {g : T → E → F} {z : T × E} (hg : JetAt r g z)
    (hr : 1 ≤ r) : ContinuousAt (fun w : T × E => fderiv ℝ (g w.1) w.2) z := by
  apply ((continuousMultilinearCurryFin1 ℝ E F).continuous.continuousAt.comp
    (hg.jets 1 hr)).congr
  apply Eventually.of_forall
  intro w
  ext y
  rw [comp_apply,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply,Fin.snoc_zero]

theorem JetAt.zero_off {g : T → E → F} {z : T × E} {K : Set E}
    (hK : IsClosed K) (hoff : ∀ t x, x ∉ K → g t x = 0) (hx : z.2 ∉ K) :
    JetAt r g z := by
  have he : ∀ᶠ w : T × E in 𝓝 z, g w.1 =ᶠ[𝓝 w.2] fun _ => 0 := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx)]
      with w hw
    filter_upwards [hK.isOpen_compl.mem_nhds hw] with y hy
    exact hoff w.1 y hy
  have hz : JetAt r (fun _ _ => (0:F)) z := .const contDiffAt_const
  refine ⟨?_,hz.eval.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [he] with w hw
    exact contDiffAt_const.congr_of_eventuallyEq hw
  · filter_upwards [he] with w hw
    exact hw.self_of_nhds
  · intro i hi
    apply (hz.jets i hi).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    exact (hw.iteratedFDeriv ℝ i).self_of_nhds

namespace Representative
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {c d : OpenPartialHomeomorph M E} {t : Maps r E M} {K : Set E}

theorem test (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hk : IsCompact K)
    (hK : K ⊆ c.target) (ht : valid c d K t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Maps r E M in 𝓝 t, valid c d K s ∧ ∀ y ∈ K, ∀ i : ℕ, i ≤ r →
      ‖iteratedFDeriv ℝ i (coord c d s) y - iteratedFDeriv ℝ i (coord c d t) y‖ < ε := by
  let S := {s : Maps r E M | valid c d K s ∧ ∀ y ∈ K, ∀ i : ℕ, i ≤ r →
      ‖iteratedFDeriv ℝ i (coord c d s) y - iteratedFDeriv ℝ i (coord c d t) y‖ < ε}
  have hS : S ∈ tests r E M := ⟨c,hc,d,hd,K,hk,hK,t,ht,ε,hε,rfl⟩
  have ho : IsOpen S := TopologicalSpace.isOpen_generateFrom_of_mem hS
  exact ho.mem_nhds ⟨ht,fun _ _ _ _ => by simpa using hε⟩
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chartJets (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) {x : E}
    (hx : x ∈ c.target) (hy : t (c.symm x) ∈ d.source) :
    JetAt r (fun s : Maps r E M => coord c d s) (t,x) := by
  have h1 : ContinuousAt (fun y => t (c.symm y)) x :=
    t.diffeo.continuous.continuousAt.comp (c.continuousAt_symm hx)
  have h2 := inter_mem (c.open_target.mem_nhds hx)
    (h1.preimage_mem_nhds (d.open_source.mem_nhds hy))
  obtain ⟨K,hK,hsub,hk⟩ := LocallyCompactSpace.local_compact_nhds x _ h2
  have hkt : K ⊆ c.target := fun _ hz => (hsub hz).1
  have ht : valid c d K t := fun _ hz => (hsub hz).2
  have hh : ∀ᶠ w : Maps r E M × E in 𝓝 (t,x), w.2 ∈ K :=
    continuousAt_snd.preimage_mem_nhds hK
  have hj (i : ℕ) (hi : i ≤ r) : ContinuousAt
      (fun w : Maps r E M × E => iteratedFDeriv ℝ i (coord c d w.1) w.2) (t,x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hv := ((coord_regular (f := t) hc hd hx hy).continuousAt_iteratedFDeriv
      (Nat.cast_le.mpr hi)).comp_of_eq (continuousAt_snd (p := (t,x))) rfl
    filter_upwards [hh, continuousAt_fst.eventually (test hc hd hk hkt ht (half_pos hε)),
      Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with w hw he he'
    apply lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ i (coord c d t) w.2) _)
    have hiw := he.2 w.2 hw i hi
    rw [← dist_eq_norm] at hiw
    exact (add_lt_add hiw he').trans_eq (add_halves ε)
  refine ⟨?_,?_,hj⟩
  · filter_upwards [hh, continuousAt_fst.eventually (test hc hd hk hkt ht one_pos)] with w hw he
    exact coord_regular (f := w.1) hc hd (hkt hw) (he.1 _ hw)
  · have hf := (continuousMultilinearCurryFin0 ℝ E E).continuous.continuousAt.comp
      (hj 0 (Nat.zero_le _))
    simpa only [comp_def,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply] using hf

end Representative
end Newhouse.ManifoldTarget
