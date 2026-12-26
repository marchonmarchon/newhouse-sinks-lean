import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Disjoint supports accumulating at the zero slice

The bump at b has support of radius b/4 and equals one up to b/8.
Only one term of either series survives in this smaller interval.
The smoothness at zero will follow separately by controlling all the
derivatives of the series, since the supports are not locally finite there.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace QuadraticBirth.Layers

def level (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma level_pos (n : ℕ) : 0 < level n := pow_pos (by norm_num) _

lemma level_mem (n : ℕ) : level n ∈ Icc (0:ℝ) 1 :=
  ⟨(level_pos n).le,pow_le_one₀ (by norm_num) (by norm_num)⟩

lemma separate {n m : ℕ} (h : n < m) : level m ≤ level n / 2 := by
  have h' : level m ≤ level (n+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  simpa only [level,pow_succ,mul_one_div] using h'

def bump (n : ℕ) : ContDiffBump (level n) where
  rIn := level n / 8
  rOut := level n / 4
  rIn_pos := div_pos (level_pos n) (by norm_num)
  rIn_lt_rOut := by linarith [level_pos n]

theorem local_values (n : ℕ) :
    ∀ᶠ x in 𝓝 (level n), bump n x = 1 ∧ ∀ m, m ≠ n → bump m x = 0 := by
  filter_upwards [ball_mem_nhds (level n) (bump n).rIn_pos] with x hx
  refine ⟨(bump n).one_of_mem_closedBall (ball_subset_closedBall hx),?_⟩
  have h : |x - level n| < level n / 8 := by
    rw [← Real.dist_eq]; exact hx
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  intro m hm
  apply (bump m).zero_of_le_dist
  rw [Real.dist_eq]
  change level m / 4 ≤ _
  rcases lt_or_gt_of_ne hm with hmn|hnm
  · exact (show level m / 4 ≤ -(x-level m) by linarith [separate hmn, level_pos m]).trans
      (neg_le_abs _)
  · exact (show level m / 4 ≤ x-level m by linarith [separate hnm, level_pos n]).trans
      (le_abs_self _)

def plateau (n : ℕ) (x : ℝ) := bump n x
def restoring (n : ℕ) (x : ℝ) := bump n x * (level n - x)

lemma plateau_smooth (n : ℕ) : ContDiff ℝ ∞ (plateau n) := (bump n).contDiff
lemma plateau_supported (n : ℕ) : HasCompactSupport (plateau n) := (bump n).hasCompactSupport
lemma restoring_smooth (n : ℕ) : ContDiff ℝ ∞ (restoring n) :=
  (plateau_smooth n).mul (contDiff_const.sub contDiff_id)
lemma restoring_supported (n : ℕ) : HasCompactSupport (restoring n) :=
  (plateau_supported n).mul_right (f' := fun x => level n - x)

theorem plateau_series (d : ℕ → ℝ) (n : ℕ) :
    (fun x => ∑' m, d m * plateau m x) =ᶠ[𝓝 (level n)] fun _ => d n := by
  filter_upwards [local_values n] with x hx
  simp only [plateau]
  rw [tsum_eq_single n (fun m hm => by rw [hx.2 m hm, mul_zero]),hx.1,mul_one]

theorem restoring_series (d : ℕ → ℝ) (n : ℕ) :
    (fun x => ∑' m, d m * restoring m x) =ᶠ[𝓝 (level n)] fun x => d n * (level n-x) := by
  filter_upwards [local_values n] with x hx
  simp only [restoring]
  rw [tsum_eq_single n (fun m hm => by rw [hx.2 m hm, zero_mul, mul_zero]),hx.1,one_mul]

end QuadraticBirth.Layers
