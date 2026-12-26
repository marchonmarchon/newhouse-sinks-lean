import TangentCorrection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The local pass and the finite excursion

A passage carries no return-map estimate after the excursion, or perturbed
orbit. The finite excursion is composed here. A uniform ball about the
landing misses every intermediate iterate. This permits the same support
for all perturbations, even as the period goes to infinity.
-/
noncomputable section
open Filter Topology Function ClassicalNewhouse1996 Set Metric
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def passJac (f : X → X) (x : ℕ → X) (n : ℕ) := fderiv ℝ (f^[n]) (x n)

/-- Data at the two ends of an orbit segment, before the excursion. -/
structure Passage (f : X → X) (q w : X) (m : X →L[ℝ] ℝ) (u : X) where
  x : ℕ → X
  entry : Tendsto x atTop (𝓝 q)
  exit : Tendsto (fun n => f^[n] (x n)) atTop (𝓝 w)
  away : ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ j, 0 < j → j ≤ n → r < dist (f^[j] (x n)) q
  normal : ∃ (e : X) (d : X →L[ℝ] ℝ), m e = 1 ∧ d u = 1
  profile : RankProfile (passJac f x) m u

lemma c1_iterate {f : X → X} (hf : ContDiff ℝ 1 f) (k : ℕ) :
    ContDiff ℝ 1 (f^[k]) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
    rw [iterate_succ]
    exact ih.comp hf

lemma invertible_jet [FiniteDimensional ℝ X] (f : X ≃ₜ X)
    (hf : ContDiff ℝ 1 f) (hi : ContDiff ℝ 1 f.symm) (x : X) (k : ℕ) :
    ∃ G : X ≃L[ℝ] X, fderiv ℝ (⇑f)^[k] x = (G : X →L[ℝ] X) := by
  let F := (⇑f)^[k]
  let H := (⇑f.symm)^[k]
  let D := fderiv ℝ F x
  have he : H ∘ F = id := funext ((show LeftInverse f.symm f from f.symm_apply_apply).iterate k)
  have h := (((c1_iterate hi k).differentiable one_ne_zero) (F x)).hasFDerivAt.comp x
    (((c1_iterate hf k).differentiable one_ne_zero) x).hasFDerivAt
  change HasFDerivAt (H ∘ F) ((fderiv ℝ H (F x)).comp D) x at h
  rw [he] at h
  have hD : Injective D := by
    intro v w hv
    have h' := h.unique (hasFDerivAt_id x)
    have hleft : LeftInverse (fderiv ℝ H (F x)) D := by
      intro z
      exact DFunLike.congr_fun h' z
    exact hleft.injective hv
  exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv,rfl⟩

variable {f : X → X} {q w : X} {m : X →L[ℝ] ℝ} {u : X}
  (D : Passage f q w m u) {k : ℕ}

lemma Passage.approach (hc : Continuous f) (hloop : f^[k] w = q) :
    Tendsto (fun n => f^[n+k] (D.x n)) atTop (𝓝 q) := by
  have h := ((hc.iterate k).tendsto w).comp D.exit
  rw [hloop] at h
  simpa only [Nat.add_comm _ k,iterate_add_apply,Function.comp_def] using h

theorem Passage.separated (hc : Continuous f)
    (hmiss : ∀ j, j < k → f^[j] w ≠ q) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ j, 0 < j → j < n+k →
      r < dist (f^[j] (D.x n)) q := by
  obtain ⟨r,hr,ha⟩ := D.away
  have hnear : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ j : Fin k, δ < dist (f^[j.val] w) q := by
    apply eventually_all.mpr
    intro j
    exact gt_mem_nhds (dist_pos.mpr (hmiss _ j.isLt))
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∀ j : Fin k, δ < dist (f^[j.val] w) q) ∧ δ < r :=
    (hnear.and (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,⟨hδ,hsmall⟩,hpos⟩ := (hs.and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  have htail : ∀ᶠ n in atTop, ∀ i : Fin k, δ < dist (f^[i.val] (f^[n] (D.x n))) q := by
    apply eventually_all.mpr
    intro i
    exact ((((hc.iterate i.val).tendsto w).comp D.exit).dist
      (tendsto_const_nhds (x := q))).eventually (lt_mem_nhds (hδ i))
  refine ⟨δ,hpos,?_⟩
  filter_upwards [ha,htail] with n hn ht
  intro j hj hjk
  by_cases h : j ≤ n
  · exact lt_trans hsmall (hn j hj h)
  · have hv := ht ⟨j-n,by omega⟩
    simpa only [← iterate_add_apply, Nat.sub_add_cancel (by omega : n ≤ j)] using hv

end Newhouse
