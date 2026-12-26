import SmoothQuadratic
import LocalAttraction

/-!
# Explicit windows, with phase attraction for the global diffeomorphism

The windows in this file are sufficient sets of parameters for each
prescribed period. Their disjointness shows why this calculation alone
does not give simultaneous coexistence. It says nothing about the absence
of other sinks outside the certified windows.
-/

noncomputable section
open Filter Topology Set Function ClassicalNewhouse1996
namespace QuadraticBirth

/-- A closed parameter band of positive width. -/
def band (k : ℕ) : Set ℝ :=
  let t := (1/2:ℝ)^k
  Icc (t+2*t^2-t^2/64) (t+2*t^2+t^2/64)

theorem band_interior (k : ℕ) : (interior (band k)).Nonempty := by
  unfold band
  rw [interior_Icc]
  apply Set.nonempty_Ioo.mpr
  have ht : 0 < ((1/2:ℝ)^k)^2 := by positivity
  linarith

theorem disjoint_bands {j k : ℕ} (h : j < k) : Disjoint (band j) (band k) := by
  let s := (1/2:ℝ)^j
  let t := (1/2:ℝ)^k
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hpow : t ≤ s*(1/2) := by
    rw [show s*(1/2) = (1/2:ℝ)^(j+1) from (pow_succ _ _).symm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hsq : 4*t^2 ≤ s^2 := by
    have h' : 2*t ≤ s := by linarith
    nlinarith [mul_self_le_mul_self (by positivity) h']
  apply Set.disjoint_left.mpr
  intro μ hj hk
  have hm₁ : s+2*s^2-s^2/64 ≤ μ := hj.1
  have hm₂ : μ ≤ t+2*t^2+t^2/64 := hk.2
  linarith [sq_nonneg t]

/-- The lower cutoff k = 3 follows from the derivative bound 2·2⁻ᵏ ≤ 1/4. -/
theorem band_period {k : ℕ} (hk : 3 ≤ k) {μ : ℝ} (hμ : μ ∈ band k) :
    k+1 ∈ sinkPeriods box (smoothFamily μ) := by
  let t := (1/2:ℝ)^k
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans (by norm_num)
  let M := (μ - (t+2*t^2))/t^2
  have hM : |M| ≤ 1/64 := by
    have hμ' : μ ∈ Icc (t+2*t^2-t^2/64) (t+2*t^2+t^2/64) := hμ
    unfold M
    rw [abs_div,abs_of_pos (sq_pos_of_pos ht),div_le_iff₀ (sq_pos_of_pos ht)]
    exact abs_le.mpr ⟨by linarith [hμ'.1],by linarith [hμ'.2]⟩
  have hq : |(-2:ℝ)*(1/4*2)^k| ≤ 1/4 := by
    rw [show (1/4:ℝ)*2 = 1/2 by norm_num, abs_mul, abs_of_pos ht]
    norm_num
    unfold t at ht'
    linarith
  apply sink_at_scale (smooth_model μ) (by norm_num) (by norm_num) k (by omega) hq hM
  have he : ((2:ℝ)^k)⁻¹ = t := by simp [t,one_div,inv_pow]
  have hs : (1/4:ℝ)^k = t^2 := by
    unfold t
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]
  rw [he,hs]
  unfold M
  rw [mul_div_cancel₀ _ (sq_pos_of_pos ht).ne']
  ring

/-- Convergence along all iterates, at every phase of the localized
least-period orbit of the explicit global diffeomorphism. -/
theorem band_attraction {k : ℕ} (hk : 3 ≤ k) {μ : ℝ} (hμ : μ ∈ band k) :
    ∃ x : Plane, minimalPeriod (smoothFamily μ) x = k+1 ∧
      orbitSet (smoothFamily μ) x ⊆ box ∧
      ∀ w ∈ orbitSet (smoothFamily μ) x, ∀ᶠ y in 𝓝 w,
        Tendsto (fun m : ℕ => dist ((⇑(smoothFamily μ))^[m] y)
          ((⇑(smoothFamily μ))^[m] w)) atTop (𝓝 0) := by
  obtain ⟨x,hx,hperiod⟩ := band_period hk hμ
  have hc : Continuous (smoothFamily μ) :=
    (smooth_family (n := 0)).continuous.comp
      (show Continuous (fun x : Plane => (μ,x)) from continuous_const.prodMk continuous_id)
  exact ⟨x,hperiod,hx.1,hx.attracts_orbit hc⟩

end QuadraticBirth

