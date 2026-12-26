import Closing
import DiffeoTopology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Turning approximate contacts into exact contacts

One rank-one linear correction matches the two tangent vectors. Its
translation part matches the points. The support stays in a fixed ball
even as the two points converge to its center.
-/
noncomputable section
open Filter Topology Set Metric Function LocalPerturbation
namespace Newhouse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p d : X} (χ : ContDiffBump p)

/-- Exact matching of points and directions by smooth shifts tending
to the identity in every derivative order. -/
theorem contact_tilt {y z u v : ℕ → X} (hy : Tendsto y atTop (𝓝 p))
    (hz : Tendsto z atTop (𝓝 p)) (hu : Tendsto u atTop (𝓝 d))
    (hv : Tendsto v atTop (𝓝 d)) (hd : d ≠ 0) :
    ∃ a : ℕ → Param X, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, shift χ (a n) (y n) = z n ∧
        fderiv ℝ (shift χ (a n)) (y n) (u n) = v n := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  let L : X →L[ℝ] ℝ := ℓ.toContinuousLinearMap
  have h1 : L d = 1 := hℓ
  have hL : Tendsto (fun n => L (u n)) atTop (𝓝 1) := by
    simpa only [h1] using (L.continuous.tendsto d).comp hu
  let w := fun n => (L (u n))⁻¹ • (v n - u n)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [sub_self, smul_zero] using (hL.inv₀ one_ne_zero).smul (hv.sub hu)
  let A := fun n => L.smulRight (w n)
  have hA : Tendsto A atTop (𝓝 0) :=
    ((ContinuousLinearMap.smulRightL ℝ X X L).continuous.tendsto 0).comp hw |>
      fun h => by simpa only [map_zero] using h
  refine ⟨fun n => affineClose (z n) (y n) (A n), affineClose_limit hz hy hA, ?_⟩
  filter_upwards [hL.eventually_ne one_ne_zero,
    hy.eventually (ball_mem_nhds p χ.rIn_pos)] with n hn hmem
  let a := affineClose (z n) (y n) (A n)
  have he : shift χ a =ᶠ[𝓝 (y n)] fun x => x + a.1 + A n x := by
    filter_upwards [closedBall_mem_nhds_of_mem hmem] with x hx
    exact shift_of_mem χ a hx
  constructor
  · rw [he.self_of_nhds]
    change y n + (z n - y n - A n (y n)) + A n (y n) = z n
    abel
  · have ha := (((hasFDerivAt_id (𝕜 := ℝ) (y n)).add_const a.1).add
      (A n).hasFDerivAt).congr_of_eventuallyEq he
    rw [ha.fderiv]
    change u n + L (u n) • ((L (u n))⁻¹ • (v n - u n)) = v n
    rw [smul_inv_smul₀ hn, add_sub_cancel]

/-- At the marked parameter, the perturbed first curve and the second
curve have the same value and the same nonzero velocity. -/
theorem curve_contact {γ δ : ℕ → ℝ → X} {u v : ℕ → X}
    (hy : Tendsto (fun n => γ n 0) atTop (𝓝 p))
    (hz : Tendsto (fun n => δ n 0) atTop (𝓝 p))
    (hy' : ∀ n, HasDerivAt (γ n) (u n) 0) (hz' : ∀ n, HasDerivAt (δ n) (v n) 0)
    (hu : Tendsto u atTop (𝓝 d)) (hv : Tendsto v atTop (𝓝 d)) (hd : d ≠ 0) :
    ∃ a : ℕ → Param X, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (shift χ (a n) ∘ γ n) 0 = δ n 0 ∧
        HasDerivAt (shift χ (a n) ∘ γ n) (v n) 0 ∧ HasDerivAt (δ n) (v n) 0 ∧ v n ≠ 0 := by
  obtain ⟨a, ha, he⟩ := contact_tilt χ hy hz hu hv hd
  refine ⟨a, ha, ?_⟩
  filter_upwards [he, hv.eventually_ne hd] with n hn hvn
  have hs : Differentiable ℝ (shift χ (a n)) :=
    ((smooth_shift χ).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine ⟨hn.1, ?_, hz' n, hvn⟩
  rw [← hn.2]
  exact (hs _).hasFDerivAt.comp_hasDerivAt 0 (hy' n)

end Newhouse
