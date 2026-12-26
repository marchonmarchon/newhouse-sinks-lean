import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Joint continuity of partial jets under composition

The parameter space is only topological. The derivative is always taken
in the second variable. The finite Faà di Bruno formula expresses every
composite jet as a sum of continuous operations on lower jets.
-/

noncomputable section
open Function Set Filter Topology
open scoped ContDiff

namespace Newhouse.ManifoldTarget
variable {T E F D : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ}

/-- Joint continuity of the state jets at a point, with fiberwise
regularity in a neighborhood of that point. -/
structure JetAt (r : ℕ) (G : T → E → F) (z : T × E) : Prop where
  reg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ r (G w.1) w.2
  eval : ContinuousAt (uncurry G) z
  jets : ∀ i : ℕ, i ≤ r →
    ContinuousAt (fun w : T × E => iteratedFDeriv ℝ i (G w.1) w.2) z

namespace JetAt

theorem const {f : E → F} {z : T × E} (hf : ContDiffAt ℝ r f z.2) :
    JetAt r (fun _ => f) z where
  reg := continuousAt_snd.eventually (hf.eventually (by simp))
  eval := hf.continuousAt.comp continuousAt_snd
  jets _ hi := (hf.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hi)).comp continuousAt_snd

theorem taylor {X : Type*} [TopologicalSpace X] {x : X}
    {p : X → FormalMultilinearSeries ℝ E F} {q : X → FormalMultilinearSeries ℝ F D}
    {i : ℕ}
    (hp : ∀ j ≤ i, ContinuousAt (fun y => p y j) x)
    (hq : ∀ j ≤ i, ContinuousAt (fun y => q y j) x) :
    ContinuousAt (fun y => (q y).taylorComp (p y) i) x := by
  unfold FormalMultilinearSeries.taylorComp
  apply tendsto_finset_sum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F D
  have h₁ := hq c.length c.length_le
  have h₂ : ContinuousAt (fun y m => p y (c.partSize m)) x :=
    continuousAt_pi.mpr fun m => hp _ (c.partSize_le m)
  exact B.continuousAt_uncurry_of_multilinear.comp (h₁.prodMk_nhds h₂)

theorem comp {G : T → F → D} {H : T → E → F} {z : T × E}
    (hg : JetAt r G (z.1,H z.1 z.2)) (hh : JetAt r H z) :
    JetAt r (fun t => G t ∘ H t) z := by
  have hM : ContinuousAt (fun w : T × E => (w.1,H w.1 w.2)) z :=
    continuousAt_fst.prodMk hh.eval
  have hreg : ∀ᶠ w : T × E in 𝓝 z, ContDiffAt ℝ r (G w.1) (H w.1 w.2) :=
    hM.eventually hg.reg
  refine ⟨?_,hg.eval.comp_of_eq hM rfl,?_⟩
  · filter_upwards [hreg,hh.reg] with w hw hw'
    exact hw.comp _ hw'
  · intro i hi
    have ht := taylor (p := fun w : T × E => ftaylorSeries ℝ (H w.1) w.2)
      (q := fun w : T × E => ftaylorSeries ℝ (G w.1) (H w.1 w.2)) (i := i) (x := z)
      (fun j hj => hh.jets j (hj.trans hi))
      (fun j hj => (hg.jets j (hj.trans hi)).comp_of_eq hM rfl)
    apply ht.congr_of_eventuallyEq
    filter_upwards [hreg,hh.reg] with w hw hw'
    exact iteratedFDeriv_comp hw hw' (Nat.cast_le.mpr hi)

end JetAt
end Newhouse.ManifoldTarget
