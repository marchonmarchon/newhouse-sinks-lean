import SmoothLocalization

/-!
# Smooth compact realization by radial conjugation

If a diffeomorphism is the identity near zero, conjugation by dilations
extends smoothly through parameter zero. Each point has a neighborhood
on which the conjugated family is identically the identity for small t.
-/

noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace Newhouse.Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilate (f : E → E) (t : ℝ) (x : E) : E := if t = 0 then x else t⁻¹ • f (t • x)

@[simp] theorem dilate_zero (f : E → E) (x : E) : dilate f 0 x = x := by simp [dilate]
@[simp] theorem dilate_one (f : E → E) (x : E) : dilate f 1 x = f x := by simp [dilate]

variable {f g : E → E}

theorem dilate_smooth (hf : ContDiff ℝ ∞ f) (hid : f =ᶠ[𝓝 0] id) :
    ContDiff ℝ ∞ (fun z : ℝ × E => dilate f z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hm : ContDiff ℝ ∞ (fun a : ℝ × E => a.1 • a.2) := contDiff_fst.smul contDiff_snd
  by_cases hz : z.1 = 0
  · apply contDiffAt_snd.congr_of_eventuallyEq
    have he : ∀ᶠ a : ℝ × E in 𝓝 z, f (a.1 • a.2) = a.1 • a.2 := by
      have hc : Tendsto (fun a : ℝ × E => a.1 • a.2) (𝓝 z) (𝓝 0) := by
        simpa only [hz,zero_smul] using hm.continuous.tendsto z
      exact hc.eventually hid
    filter_upwards [he] with a ha
    by_cases h : a.1 = 0
    · simp [h]
    · simp [dilate,h,ha]
  · have hd : ContDiffAt ℝ ∞ (fun a : ℝ × E => a.1⁻¹ • f (a.1 • a.2)) z :=
      (contDiffAt_fst.inv hz).smul (hf.comp hm).contDiffAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hz] with a ha
    exact if_neg ha

theorem dilate_left (h : LeftInverse g f) (t : ℝ) :
    LeftInverse (dilate g t) (dilate f t) := by
  intro x
  by_cases ht : t = 0
  · simp [ht]
  simp only [dilate,if_neg ht,smul_inv_smul₀ ht,h (t • x),inv_smul_smul₀ ht]

theorem dilate_slice (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (dilate f t) := by
  by_cases ht : t = 0
  · rw [ht,show dilate f 0 = id from funext (dilate_zero f)]
    exact contDiff_id
  rw [show dilate f t = fun x => t⁻¹ • f (t • x) from funext fun _ => if_neg ht]
  exact contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id))

variable [FiniteDimensional ℝ E]

/-- Compactly realize f on K assuming an identity germ at zero. -/
theorem realize_germ {K : Set E} (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ f) (hid : f =ᶠ[𝓝 0] id)
    (hg : ContDiff ℝ ∞ g) (hl : LeftInverse g f) (hr : RightInverse g f) :
    Join K id f := by
  have hi (t : ℝ) : ∃ G, ContDiff ℝ ∞ G ∧ LeftInverse G (dilate f t) ∧
      RightInverse G (dilate f t) :=
    ⟨dilate g t,dilate_slice hg t,dilate_left hl t,dilate_left hr t⟩
  have h := join hK (dilate_smooth hf hid) hi 0 1
  rwa [show dilate f 0 = id from funext (dilate_zero f),
       show dilate f 1 = f from funext (dilate_one f)] at h

end Newhouse.Localization
