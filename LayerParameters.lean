import SmallSeries
import DyadicLayers
import Mathlib.Tactic.FieldSimp

/-! Smooth scalar controls for an arbitrary sequence of splitting centers.
Three nonnegative coefficient sequences encode slope and intercept. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace QuadraticBirth.Layers

theorem controls (r : ℕ → ℝ) :
    ∃ (a : ℕ → ℝ) (μ : ℝ → ℝ → ℝ), (∀ n, 0 < a n) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => μ p.1 p.2) ∧
    ∀ n, ∀ᶠ x in 𝓝 (level n), ∀ t, μ t x = a n * (t - r n) := by
  obtain ⟨c,hc,good⟩ := exists_small_series plateau plateau_smooth plateau_supported
  let a := fun n => c n / (1 + |r n|)
  let b := fun n => a n * max (r n) 0
  let d := fun n => a n * max (-r n) 0
  have ha (n) : 0 < a n := div_pos (hc n) (by positivity)
  have he (n) : a n * (1 + |r n|) = c n := div_mul_cancel₀ _ (by positivity)
  have ha' (n) : a n ≤ c n := by
    linarith [he n,mul_nonneg (ha n).le (abs_nonneg (r n))]
  have hb (n) : 0 ≤ b n := mul_nonneg (ha n).le (le_max_right _ _)
  have hd (n) : 0 ≤ d n := mul_nonneg (ha n).le (le_max_right _ _)
  have hb' (n) : b n ≤ c n := by
    rw [← he n]
    exact mul_le_mul_of_nonneg_left
      (max_le (by linarith [le_abs_self (r n)]) (by positivity)) (ha n).le
  have hd' (n) : d n ≤ c n := by
    rw [← he n]
    exact mul_le_mul_of_nonneg_left
      (max_le (by linarith [neg_le_abs (r n)]) (by positivity)) (ha n).le
  let s := fun (u : ℕ → ℝ) (x : ℝ) => ∑' m, u m * plateau m x
  let μ := fun (t x : ℝ) => t * s a x - s b x + s d x
  refine ⟨a,μ,ha,?_,?_⟩
  · exact ((contDiff_fst.mul ((good a (fun n => (ha n).le) ha').1.comp contDiff_snd)).sub
      ((good b hb hb').1.comp contDiff_snd)).add ((good d hd hd').1.comp contDiff_snd)
  · intro n
    filter_upwards [plateau_series a n,plateau_series b n,plateau_series d n] with x hx hy hz
    intro t
    change t * s a x - s b x + s d x = _
    rw [show s a x = a n from hx,show s b x = b n from hy,show s d x = d n from hz]
    unfold b d
    rcases le_total (r n) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring

theorem base_control :
    ∃ (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, |deriv g x| ≤ 1/2) ∧
      ∀ n, g (level n) = 0 ∧ ∃ v, HasDerivAt g v (level n) ∧ |1+v| < 1 := by
  obtain ⟨c,hc,good⟩ := exists_small_series restoring restoring_smooth restoring_supported
  let d := fun n => min (c n) (1/2)
  have hd (n) : 0 < d n := lt_min (hc n) (by norm_num)
  have hg := good d (fun n => (hd n).le) (fun n => min_le_left _ _)
  refine ⟨_,hg.1,hg.2,?_⟩
  intro n
  have he := restoring_series d n
  refine ⟨he.eq_of_nhds.trans (by simp),d n * (0 - 1),?_,?_⟩
  · have hj := ((hasDerivAt_const (level n) (level n)).sub
      (hasDerivAt_id' (level n))).const_mul (d n)
    exact hj.congr_of_eventuallyEq he
  · have hn : d n ≤ 1 / 2 := min_le_right _ _
    exact abs_lt.mpr ⟨by linarith,by linarith [hd n]⟩

end QuadraticBirth.Layers
