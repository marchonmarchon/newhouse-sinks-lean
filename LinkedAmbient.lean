import LinkedCore
import DiffeoTopology

/-!
# Approximation in the ambient compact-open Cʳ topology

At every point of the folded horseshoe curve in the linkage interval, every
ambient neighborhood contains a nonempty open family with any prescribed
finite number of sinks. The neighborhood also contains an actual map with
infinitely many sinks. The openness assertion is for a finite threshold.
-/
noncomputable section
open scoped ContDiff
open Set Function Filter Topology ClassicalNewhouse1996 Newhouse QuadraticBirth
namespace LinkedHorseshoe

/-- Joint smoothness implies smoothness of the partial jets of each order. -/
theorem jet_smooth {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {G : P → X → X}
    (hg : ContDiff ℝ ∞ (uncurry G)) (i : ℕ) :
    ContDiff ℝ ∞ (fun z : P × X => iteratedFDeriv ℝ i (G z.1) z.2) := by
  induction i with
  | zero => exact (continuousMultilinearCurryFin0 ℝ X X).symm.contDiff.comp hg
  | succ i ih =>
    have hh : ContDiff ℝ ∞ (uncurry fun a : P × X => iteratedFDeriv ℝ i (G a.1)) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hd := hh.fderiv (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × X → X)) (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => X) X).symm.contDiff.comp hd

theorem curve_continuous {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ} (G : P → CrDiffeo r X)
    (hg : ContDiff ℝ ∞ (fun z : P × X => G z.1 z.2)) : Continuous G := by
  apply CrDiffeo.embedding_jets.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (jet_smooth (G := fun p => ⇑(G p)) hg i.val).continuous

private def atParameter {r : ℕ} {G : ℝ → Plane ≃ Plane}
    (hf : ContDiff ℝ r (fun z : ℝ × Plane => G z.1 z.2))
    (hi : ContDiff ℝ r (fun z : ℝ × Plane => (G z.1).symm z.2))
    (d : ℝ) : CrDiffeo r Plane := by
  have hc : ContDiff ℝ r (fun z : Plane => (d,z)) := contDiff_const.prodMk contDiff_id
  have h : ContDiff ℝ r (⇑(G d)) := hf.comp hc
  have h' : ContDiff ℝ r (⇑(G d).symm) := hi.comp hc
  exact ⟨⟨G d,h.continuous,h'.continuous⟩,h,h'⟩

def curve (r : ℕ) : ℝ → CrDiffeo r Plane :=
  atParameter (G := family) (contDiff_infty.mp smooth_family r)
    (contDiff_infty.mp smooth_family_inverse r)

theorem continuous_curve (r : ℕ) : Continuous (curve r) :=
  curve_continuous (curve r) smooth_family

theorem ambient_infinite (r : ℕ) {d : ℝ} (hd : d ∈ Ioo (-1:ℝ) 1)
    {U : Set (CrDiffeo r Plane)} (hU : U ∈ 𝓝 (curve r d)) :
    ∃ f ∈ U, (sinkOrbits square (⇑f)).Infinite ∧
      ∀ N : ℕ, ∃ m ∈ sinkPeriods square (⇑f), N < m := by
  obtain ⟨W,_,_,hdense,hs,_⟩ := coexistence
  let q : Ioo (-1:ℝ) 1 := ⟨d,hd⟩
  have hcont := (continuous_curve r).comp
    (continuous_subtype_val (p := fun x => x ∈ Ioo (-1:ℝ) 1))
  obtain ⟨t,ht,hW⟩ := mem_closure_iff_nhds.mp (hdense q) _ (hcont.continuousAt hU)
  exact ⟨_,ht,hs t hW⟩

theorem ambient_finite {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : d ∈ Ioo (-1:ℝ) 1)
    {U : Set (CrDiffeo r Plane)} (hU : U ∈ 𝓝 (curve r d)) (N : ℕ) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      (∀ f ∈ V, AtLeast N square (⇑f)) ∧
      ∃ m > N, ∀ f ∈ V, m ∈ sinkPeriods square (⇑f) := by
  obtain ⟨f,hf,hI,hL⟩ := ambient_infinite r hd (interior_mem_nhds.mpr hU)
  obtain ⟨m,hm,hN⟩ := hL N
  have hstate := CrDiffeo.stateC1 (X := Plane) hr
  have ho := isOpen_interior (s := U) |>.inter
    ((hstate.isOpen_atLeast square_open N).inter (hstate.isOpen_sinkPeriod square_open m))
  exact ⟨_,fun _ h => interior_subset h.1,ho,⟨f,hf,atLeast_of_infinite hI N,hm⟩,
    fun _ h => h.2.1,m,hN,fun _ h => h.2.2⟩

end LinkedHorseshoe
