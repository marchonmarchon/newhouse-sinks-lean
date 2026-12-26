import ClassicalNewhouse1996
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# From derivative contraction to attraction of the actual cycle

A single differential at the marked point gives radial contraction on a
neighborhood. A two-point Lipschitz bound on that neighborhood is not needed.
First we obtain convergence along multiples of a return time, even when the
ambient map has no regularity away from the return. For a continuous map,
we then obtain convergence in phase along all times at every point of the orbit.
-/

open Filter Topology Function Set Metric
namespace ClassicalNewhouse1996

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A contracting derivative at a fixed point yields a geometric rate for
every sufficiently close starting point, in the given norm. -/
theorem geometric_attraction {g : X → X} {x : X} {L : X →L[ℝ] X}
    (hfix : g x = x) (hd : HasFDerivAt g L x) (hL : ‖L‖ < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ y in 𝓝 x, ∀ k : ℕ,
      dist (g^[k] y) x ≤ q^k * dist y x := by
  obtain ⟨q,hq,hq1⟩ := exists_between hL
  have hq0 : 0 < q := (norm_nonneg _).trans_lt hq
  have hr : ∀ᶠ y in 𝓝 x, ‖g y - g x - L (y-x)‖ ≤ (q - ‖L‖) * ‖y-x‖ :=
    (hasFDerivAtFilter_iff_isLittleO.mp hd).def (sub_pos.mpr hq)
  have hcon : ∀ᶠ y in 𝓝 x, dist (g y) x ≤ q * dist y x := by
    filter_upwards [hr] with y hy
    rw [dist_eq_norm, dist_eq_norm]
    rw [hfix] at hy
    calc
      ‖g y - x‖ ≤ ‖g y - x - L (y-x)‖ + ‖L (y-x)‖ := by
        rw [add_comm]
        exact norm_le_insert' _ _
      _ ≤ (q - ‖L‖) * ‖y-x‖ + ‖L‖ * ‖y-x‖ := add_le_add hy (L.le_opNorm _)
      _ = _ := by ring
  obtain ⟨r,hr0,hball⟩ := Metric.mem_nhds_iff.mp hcon
  refine ⟨q,hq0,hq1,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr0] with y hy
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hky : g^[k] y ∈ ball x r := by
      rw [mem_ball]
      exact ih.trans_lt ((mul_le_of_le_one_left dist_nonneg
        (pow_le_one₀ hq0.le hq1.le)).trans_lt (mem_ball.mp hy))
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (show dist (g (g^[k] y)) x ≤ q * dist (g^[k] y) x from hball hky).trans
      (mul_le_mul_of_nonneg_left ih hq0.le)

/-- The positive return time supplied by a local sink suffices. It may be a
multiple of the least period. The convergence here is in ambient coordinates. -/
theorem LocalSink.attracts_return {f : X → X} {x : X} {U : Set X}
    (h : LocalSink U f x) :
    ∃ n : ℕ, 0 < n ∧ IsPeriodicPt f n x ∧
      ∀ᶠ y in 𝓝 x, Tendsto (fun k : ℕ => f^[n*k] y) atTop (𝓝 x) := by
  obtain ⟨_,n,e,o,z,L,hn,rfl,hper,hd,hL⟩ := h
  have hfix : chartReturn f n e o z = z := by
    rw [chartReturn,hper.eq,add_sub_cancel_left,e.apply_symm_apply]
  obtain ⟨q,hq,hq1,hbasin⟩ := geometric_attraction hfix hd hL
  let φ := fun y : X => e (y-o)
  let ψ := fun w : X => o + e.symm w
  have hφ : Tendsto φ (𝓝 (o + e.symm z)) (𝓝 z) := by
    have hc : Continuous φ := e.continuous.comp (continuous_id.sub continuous_const)
    have heq : φ (o + e.symm z) = z := by simp [φ]
    simpa only [heq] using hc.tendsto (o + e.symm z)
  have hψ : Continuous ψ := continuous_const.add e.symm.continuous
  have hs : Semiconj ψ (chartReturn f n e o) (f^[n]) := by
    intro w
    simp [ψ,chartReturn]
  refine ⟨n,hn,hper,?_⟩
  filter_upwards [hφ.eventually hbasin] with y hy
  have hlim : Tendsto (fun k : ℕ => (chartReturn f n e o)^[k] (φ y)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) hy
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (dist (φ y) z)
  apply ((hψ.tendsto z).comp hlim).congr'
  filter_upwards with k
  change ψ ((chartReturn f n e o)^[k] (φ y)) = f^[n*k] y
  rw [hs.iterate_right k (φ y), iterate_mul]
  simp [ψ,φ]

omit [NormedSpace ℝ X] in
/-- Fill in all phases of a periodic orbit by continuity of finitely many
iterates. -/
theorem tracks_of_convergent_returns {f : X → X} {x y : X} {n : ℕ}
    (hf : Continuous f) (hn : 0 < n) (hp : IsPeriodicPt f n x)
    (hy : Tendsto (fun k : ℕ => f^[n*k] y) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => dist (f^[m] y) (f^[m] x)) atTop (𝓝 0) := by
  intro V hV
  change ∀ᶠ m : ℕ in atTop, dist (f^[m] y) (f^[m] x) ∈ V
  apply Filter.Eventually.atTop_of_arithmetic hn.ne'
  intro j _
  have h := tendsto_iff_dist_tendsto_zero.mp (((hf.iterate j).tendsto x).comp hy)
  filter_upwards [h hV] with k hk
  rw [Nat.add_comm,iterate_add_apply,iterate_add_apply,(hp.mul_const k).eq]
  exact hk

/-- Every point in the cycle is locally attracting in phase. Starting near
an orbit point means tracking its entire future trajectory. -/
theorem LocalSink.attracts_orbit {f : X → X} {x : X} {U : Set X}
    (h : LocalSink U f x) (hf : Continuous f) :
    ∀ w ∈ orbitSet f x, ∀ᶠ y in 𝓝 w,
      Tendsto (fun m : ℕ => dist (f^[m] y) (f^[m] w)) atTop (𝓝 0) := by
  obtain ⟨n,hn,hp,hret⟩ := h.attracts_return
  rintro _ ⟨j,rfl⟩
  let r := n - j % n
  have he : f^[r] (f^[j] x) = x := by
    unfold r
    rw [← hp.iterate_mod_apply j, ← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt j hn).le]
    exact hp.eq
  have hcont : Tendsto (f^[r]) (𝓝 (f^[j] x)) (𝓝 x) := by
    simpa only [he] using (hf.iterate r).tendsto (f^[j] x)
  filter_upwards [hcont.eventually hret] with y hy
  apply (tendsto_add_atTop_iff_nat r).mp
  simp only [iterate_add_apply, he]
  exact tracks_of_convergent_returns hf hn hp hy

end ClassicalNewhouse1996

