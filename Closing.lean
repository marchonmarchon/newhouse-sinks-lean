import LongExcursion
import LocalPerturbation

/-! # Producing a true sink at the prescribed landing

The first derivative of the correction is prescribed by the tangent
calculation. Its value closes the orbit. The same ball of support works
for every sufficiently long pass.
-/
noncomputable section
open Filter Topology Function ClassicalNewhouse1996 Set Metric LocalPerturbation
open scoped ContDiff
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def affineClose (x y : X) (L : X →L[ℝ] X) : Param X := (x - y - L y,L)

omit [FiniteDimensional ℝ X] in
lemma affineClose_limit {x y : ℕ → X} {q : X} {L : ℕ → X →L[ℝ] X}
    (hx : Tendsto x atTop (𝓝 q)) (hy : Tendsto y atTop (𝓝 q))
    (hL : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun n => affineClose (x n) (y n) (L n)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => x n - y n - L n (y n)) atTop (𝓝 0) := by
    simpa only [sub_self,ContinuousLinearMap.zero_apply] using
      (hx.sub hy).sub (apply_limit hL hy)
  exact ha.prodMk_nhds hL

theorem close_one {q x : X} (χ : ContDiffBump q) {f : X → X} (hc : Continuous f)
    {j : ℕ} (hj : 0 < j)
    (ha : ∀ i, 0 < i → i < j → χ.rOut < dist (f^[i] x) q)
    (hx : x ∈ ball q χ.rOut) (hy : f^[j] x ∈ ball q χ.rIn)
    {T : X →L[ℝ] X} (hT : HasFDerivAt (f^[j]) T x)
    (L : X →L[ℝ] X) (hl : ‖((1+L)*T)^2‖ < 1) :
    let a := affineClose x (f^[j] x) L
    LocalSink univ (shift χ a ∘ f) x ∧ minimalPeriod (shift χ a ∘ f) x = j := by
  intro a
  have h := local_return χ hc hj ha hy
  have hp : IsPeriodicPt (shift χ a ∘ f) j x := by
    change (shift χ a ∘ f)^[j] x = x
    rw [(h.self_of_nhds a).2]
    change f^[j] x + (x - f^[j] x - L (f^[j] x)) + L (f^[j] x) = x
    abel
  have hd : HasFDerivAt ((shift χ a ∘ f)^[j]) ((1+L)*T) x := by
    rw [add_mul, one_mul]
    have hd' := (hT.add_const a.1).add (L.hasFDerivAt.comp x hT)
    exact hd'.congr_of_eventuallyEq (h.mono fun _ h' => (h' a).2)
  refine ⟨sink_of_return_square hj hp hd hl,
    least_period_from_first_return _ _ _ hj hp (ball q χ.rOut) hx ?_⟩
  intro i hi hij
  rw [(h.self_of_nhds a).1 i hij]
  exact not_lt.mpr (ha i hi hij).le

variable {f : X ≃ₜ X} {q w : X} {m : X →L[ℝ] ℝ} {u : X}
  (D : Passage f q w m u) {k : ℕ}

theorem Passage.closing (hf : ContDiff ℝ 1 f) (hi : ContDiff ℝ 1 f.symm)
    (hk : 0 < k) (hloop : (⇑f)^[k] w = q) (hmiss : ∀ j, j < k → (⇑f)^[j] w ≠ q)
    (ht : m (fderiv ℝ (⇑f)^[k] w u) = 0) :
    ∃ (χ : ContDiffBump q) (a : ℕ → Param X), Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, LocalSink univ (shift χ (a n) ∘ f) (D.x n) ∧
        minimalPeriod (shift χ (a n) ∘ f) (D.x n) = n+k := by
  obtain ⟨r,hr,havoid⟩ := D.separated f.continuous hmiss
  let χ : ContDiffBump q := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨G,hG⟩ := invertible_jet f hf hi w k
  let B := fun n => fderiv ℝ (⇑f)^[k] ((⇑f)^[n] (D.x n))
  have hB : Tendsto B atTop (𝓝 (G : X →L[ℝ] X)) := by
    rw [← hG]
    exact (((c1_iterate hf k).continuous_fderiv one_ne_zero).tendsto _).comp D.exit
  rw [hG] at ht
  obtain ⟨L,hL,hlim⟩ := D.profile.tilt D.normal hB ht
  have hend := D.approach f.continuous hloop
  refine ⟨χ,_,affineClose_limit D.entry hend hL,?_⟩
  filter_upwards [havoid, D.entry.eventually (ball_mem_nhds q χ.rOut_pos),
    hend.eventually (ball_mem_nhds q χ.rIn_pos),
    hlim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : X →L[ℝ] X)‖ < 1))]
    with n ha hx hy hn
  have hd : HasFDerivAt (⇑f)^[n+k] (B n * passJac f D.x n) (D.x n) := by
    rw [Nat.add_comm n k,iterate_add]
    exact ((c1_iterate hf k).differentiable one_ne_zero _).hasFDerivAt.comp _
      ((c1_iterate hf n).differentiable one_ne_zero _).hasFDerivAt
  exact close_one χ f.continuous (by omega : 0 < n+k) ha hx hy hd (L n)
    (by rw [← mul_assoc]; exact hn)

end Newhouse
