import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coefficient bounds for series of smooth functions

For the term indexed by `n`, bound the derivatives of orders zero through
`n + 1` by a geometric majorant. Each order is then controlled eventually.
The first derivative is controlled for every term, giving a uniform bound
independent of the final choice of coefficients.
-/

noncomputable section
open Set
open scoped ContDiff

namespace QuadraticBirth

/-- Positive coefficient ceilings ensuring smooth convergence and a derivative
bound of one half for every smaller nonnegative choice of coefficients. -/
theorem exists_small_series (f : ℕ → ℝ → ℝ) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hs : ∀ n, HasCompactSupport (f n)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) →
      (∀ n, d n ≤ c n) →
      ContDiff ℝ ∞ (fun x => ∑' n, d n * f n x) ∧
      ∀ x, |deriv (fun y => ∑' n, d n * f n y) x| ≤ 1/2 := by
  let δ : ℕ → ℝ := fun n => (1/2) / 2 / 2 ^ n
  have hδ : HasSum δ (1/2) := hasSum_geometric_two' (1/2)
  have hB : ∀ n i : ℕ, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (f n) x‖ ≤ K := by
    intro n i
    have h : BddAbove (range fun x => ‖iteratedFDeriv ℝ i (f n) x‖) := by
      apply ((hf n).continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
      apply HasCompactSupport.comp_left _ norm_zero
      apply (hs n).iteratedFDeriv
    obtain ⟨K, hK⟩ := h
    exact ⟨K, fun x => hK (mem_range_self x)⟩
  choose B hB using hB
  let M : ℕ → ℝ := fun n => max 1 (((Finset.range (n+2)).image (B n)).max' (by simp))
  have hM (n) : 0 < M n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun n => δ n / M n, fun n => div_pos (by unfold δ; positivity) (hM n), ?_⟩
  intro d hd hd'
  let g (n : ℕ) := d n • f n
  have hg (n) : ContDiff ℝ ∞ (g n) := (hf n).const_smul (d n)
  have hb (n i : ℕ) (hi : i ≤ n + 1) (x : ℝ) :
      ‖iteratedFDeriv ℝ i (g n) x‖ ≤ δ n := by
    have hi' : B n i ≤ M n := by
      refine le_trans ?_ (le_max_right _ _)
      apply Finset.le_max'
      apply Finset.mem_image_of_mem
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    unfold g
    rw [iteratedFDeriv_const_smul_apply (hf n |>.contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (hd n)]
    exact (mul_le_mul_of_nonneg_left ((hB n i x).trans hi') (hd n)).trans
      ((le_div_iff₀ (hM n)).mp (hd' n))
  constructor
  · refine contDiff_tsum_of_eventually (N := ⊤) (v := fun _ => δ) (f := g) hg
      (fun _ _ => hδ.summable) ?_
    intro i _
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    exact ⟨i, fun n hn x => hb n i (Nat.le_succ_of_le hn) x⟩
  · intro x
    have h0 : Summable fun n => g n x := by
      apply Summable.of_norm_bounded hδ.summable
      intro n
      simpa only [norm_iteratedFDeriv_zero] using hb n 0 (Nat.zero_le _) x
    have h1 (n : ℕ) (y : ℝ) : ‖deriv (g n) y‖ ≤ δ n := by
      simpa only [norm_deriv_eq_norm_fderiv, norm_iteratedFDeriv_one] using
        hb n 1 (Nat.succ_pos n) y
    have hsum : Summable fun n => ‖deriv (g n) x‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => h1 n x) hδ.summable
    change |deriv (fun y => ∑' n, g n y) x| ≤ 1/2
    rw [deriv_tsum_apply hδ.summable (fun n => (hg n).differentiable (by simp)) h1 h0,
      ← Real.norm_eq_abs, ← hδ.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum).trans
      (hsum.tsum_le_tsum (fun n => h1 n x) hδ.summable)


end QuadraticBirth
