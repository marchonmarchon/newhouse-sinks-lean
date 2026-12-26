import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounded distortion for arbitrary alphabets, allowing reversing branches.
The estimate uses the absolute derivative and is uniform in word length. -/
noncomputable section
namespace SignedDistortion
open Set
abbrev I : Set ℝ := Icc 0 1

structure Branches (S : Type*) where
  f : S → ℝ → ℝ
  df : S → ℝ → ℝ
  ρ : ℝ
  L : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  L_nonneg : 0 ≤ L
  maps : ∀ j, MapsTo (f j) I I
  deriv : ∀ j x, x ∈ I → HasDerivAt (f j) (df j x) x
  nonzero : ∀ j x, x ∈ I → df j x ≠ 0
  upper : ∀ j x, x ∈ I → |df j x| ≤ ρ
  log_lip : ∀ j x y, x ∈ I → y ∈ I →
    |Real.log (abs (df j x)) - Real.log (abs (df j y))| ≤ L*|x-y|
  orient : ∀ j, StrictMonoOn (f j) I ∨ StrictAntiOn (f j) I

namespace Branches

variable {S : Type*} (B : Branches S)

def word : List S → ℝ → ℝ
  | [], x => x
  | j::w, x => B.f j (word w x)

def dw : List S → ℝ → ℝ
  | [], _ => 1
  | j::w, x => B.df j (B.word w x)*dw w x

theorem word_append (u v : List S) (x : ℝ) :
    B.word (u++v) x = B.word u (B.word v x) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [word,ih]

theorem word_maps (w : List S) {x : ℝ} (hx : x ∈ I) : B.word w x ∈ I := by
  induction w with
  | nil => exact hx
  | cons j w ih => exact B.maps j ih

theorem word_deriv (w : List S) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (B.word w) (B.dw w x) x := by
  induction w with
  | nil => exact hasDerivAt_id x
  | cons j w ih => exact (B.deriv j _ (B.word_maps w hx)).comp x ih

theorem word_cont (w : List S) : ContinuousOn (B.word w) I :=
  fun _ hx => (B.word_deriv w hx).continuousAt.continuousWithinAt

theorem dw_nonzero (w : List S) {x : ℝ} (hx : x ∈ I) : B.dw w x ≠ 0 := by
  induction w with
  | nil => norm_num [dw]
  | cons j w ih => exact mul_ne_zero (B.nonzero j _ (B.word_maps w hx)) ih

theorem dw_upper (w : List S) {x : ℝ} (hx : x ∈ I) : |B.dw w x| ≤ B.ρ^w.length := by
  induction w with
  | nil => norm_num [dw]
  | cons j w ih =>
    simp only [dw,abs_mul,List.length_cons,pow_succ]
    calc
      _ ≤ B.ρ*|B.dw w x| := mul_le_mul_of_nonneg_right (B.upper j _ (B.word_maps w hx)) (abs_nonneg _)
      _ ≤ B.ρ*B.ρ^w.length := mul_le_mul_of_nonneg_left ih B.ρ_pos.le
      _ = _ := mul_comm _ _

theorem secant (w : List S) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ x ∈ I, |B.word w b-B.word w a| = |B.dw w x| *(b-a) := by
  have hi : Icc a b ⊆ I := fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (B.word w) (B.dw w) hab
    ((B.word_cont w).mono hi) (fun x hx => B.word_deriv w (hi ⟨hx.1.le,hx.2.le⟩))
  have he := ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm
  exact ⟨x,hi ⟨hx.1.le,hx.2.le⟩,by rw [he,abs_mul,abs_of_pos (sub_pos.mpr hab)]⟩

theorem word_contract (w : List S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |B.word w x-B.word w y| ≤ B.ρ^w.length*|x-y| := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨z,hz,he⟩ := B.secant w hx hy h
    rw [abs_sub_comm (B.word w x) (B.word w y),he,abs_of_neg (sub_neg.mpr h),neg_sub]
    exact mul_le_mul_of_nonneg_right (B.dw_upper w hz) (sub_nonneg.mpr h.le)
  · subst y; simp
  · obtain ⟨z,hz,he⟩ := B.secant w hy hx h
    rw [he,abs_of_pos (sub_pos.mpr h)]
    exact mul_le_mul_of_nonneg_right (B.dw_upper w hz) (sub_nonneg.mpr h.le)

theorem word_orient (w : List S) : StrictMonoOn (B.word w) I ∨ StrictAntiOn (B.word w) I := by
  induction w with
  | nil => exact Or.inl (fun _ _ _ _ h => h)
  | cons j w ih =>
    rcases B.orient j with hj | hj <;> rcases ih with hw | hw
    · exact Or.inl (fun x hx y hy h => hj (B.word_maps w hx) (B.word_maps w hy) (hw hx hy h))
    · exact Or.inr (fun x hx y hy h => hj (B.word_maps w hy) (B.word_maps w hx) (hw hx hy h))
    · exact Or.inr (fun x hx y hy h => hj (B.word_maps w hx) (B.word_maps w hy) (hw hx hy h))
    · exact Or.inl (fun x hx y hy h => hj (B.word_maps w hy) (B.word_maps w hx) (hw hx hy h))

theorem word_inj (w : List S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (h : B.word w x = B.word w y) : x = y := by
  rcases lt_trichotomy x y with hxy | he | hyx
  · rcases B.word_orient w with hm | hm
    · exact False.elim ((ne_of_lt (hm hx hy hxy)) h)
    · exact False.elim ((ne_of_gt (hm hx hy hxy)) h)
  · exact he
  · rcases B.word_orient w with hm | hm
    · exact False.elim ((ne_of_lt (hm hy hx hyx)) h.symm)
    · exact False.elim ((ne_of_gt (hm hy hx hyx)) h.symm)

def C : ℝ := B.L/(1-B.ρ)
def D : ℝ := Real.exp B.C

theorem C_nonneg : 0 ≤ B.C := div_nonneg B.L_nonneg (by linarith [B.ρ_lt])
theorem C_identity : B.C*(1-B.ρ)=B.L := div_mul_cancel₀ _ (sub_ne_zero.mpr B.ρ_lt.ne')

theorem log_distortion (w : List S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |Real.log (abs (B.dw w x)) - Real.log (abs (B.dw w y))| ≤ B.C*(1-B.ρ^w.length)*|x-y| := by
  induction w with
  | nil => simp [dw]
  | cons j w ih =>
    have hp := abs_ne_zero.mpr (B.dw_nonzero w hx)
    have hq := abs_ne_zero.mpr (B.dw_nonzero w hy)
    have hpx := B.word_maps w hx
    have hpy := B.word_maps w hy
    simp only [dw,abs_mul,List.length_cons,Real.log_mul (abs_ne_zero.mpr (B.nonzero j _ hpx)) hp,
      Real.log_mul (abs_ne_zero.mpr (B.nonzero j _ hpy)) hq]
    let a := Real.log (abs (B.df j (B.word w x))) - Real.log (abs (B.df j (B.word w y)))
    let c := Real.log (abs (B.dw w x)) - Real.log (abs (B.dw w y))
    have hA : |a| ≤ B.L*(B.ρ^w.length*|x-y|) :=
      (B.log_lip j _ _ hpx hpy).trans (mul_le_mul_of_nonneg_left (B.word_contract w hx hy) B.L_nonneg)
    have hsum : B.L*B.ρ^w.length+B.C*(1-B.ρ^w.length)=B.C*(1-B.ρ^(w.length+1)) := by
      rw [← B.C_identity,pow_succ]; ring
    calc
      _ = |a+c| := by dsimp [a,c]; congr 1; ring
      _ ≤ |a|+|c| := abs_add_le _ _
      _ ≤ B.L*(B.ρ^w.length*|x-y|)+B.C*(1-B.ρ^w.length)*|x-y| := add_le_add hA ih
      _ = B.C*(1-B.ρ^(w.length+1))*|x-y| := by rw [← hsum]; ring

theorem distortion (w : List S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |B.dw w x| ≤ B.D*|B.dw w y| := by
  have hxy : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hp : 0 ≤ B.ρ^w.length := pow_nonneg B.ρ_pos.le _
  have hp' : B.ρ^w.length ≤ 1 := pow_le_one₀ B.ρ_pos.le B.ρ_lt.le
  have hC := B.C_nonneg
  have hh : Real.log (abs (B.dw w x)) - Real.log (abs (B.dw w y)) ≤ B.C := calc
    _ ≤ |Real.log (abs (B.dw w x)) - Real.log (abs (B.dw w y))| := le_abs_self _
    _ ≤ B.C*(1-B.ρ^w.length)*|x-y| := B.log_distortion w hx hy
    _ ≤ B.C*(1-B.ρ^w.length)*1 := mul_le_mul_of_nonneg_left hxy (mul_nonneg hC (sub_nonneg.mpr hp'))
    _ ≤ B.C := by rw [mul_one]; simpa using mul_le_mul_of_nonneg_left (show 1-B.ρ^w.length ≤ 1 by linarith) hC
  have he := Real.exp_le_exp.mpr (show Real.log (abs (B.dw w x)) ≤ B.C+Real.log (abs (B.dw w y)) by linarith)
  simpa only [D,Real.exp_add,Real.exp_log (abs_pos.mpr (B.dw_nonzero w hx)),
    Real.exp_log (abs_pos.mpr (B.dw_nonzero w hy))] using he

theorem interval_distortion (w : List S) {a b c d : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hcd : c < d) :
    |B.word w b-B.word w a| *(d-c) ≤ B.D*|B.word w d-B.word w c| *(b-a) := by
  obtain ⟨x,hx,he⟩ := B.secant w ha hb hab
  obtain ⟨y,hy,hf⟩ := B.secant w hc hd hcd
  rw [he,hf]
  calc
    _ ≤ (B.D*|B.dw w y|)*(b-a)*(d-c) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (B.distortion w hx hy) (sub_nonneg.mpr hab.le)) (sub_nonneg.mpr hcd.le)
    _ = _ := by ring

/-- A first-level bridge ratio survives any common word, including
orientation reversal, with at most the uniform distortion loss. -/
theorem ratio_transport (w : List S) {a b c d τ : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hcd : c < d) (hτ : 0 ≤ τ) (hr : τ*(b-a) ≤ d-c) :
    (τ/B.D)*|B.word w b-B.word w a| ≤ |B.word w d-B.word w c| := by
  have hD : 0 < B.D := Real.exp_pos _
  have h := B.interval_distortion w ha hb hc hd hab hcd
  have hh := mul_le_mul_of_nonneg_left hr (abs_nonneg (B.word w b-B.word w a))
  have hmul : (τ*|B.word w b-B.word w a|)*(b-a) ≤
      (B.D*|B.word w d-B.word w c|)*(b-a) := by nlinarith only [h,hh]
  have hh' : τ*|B.word w b-B.word w a| ≤ B.D*|B.word w d-B.word w c| :=
    le_of_mul_le_mul_right hmul (sub_pos.mpr hab)
  calc
    _ = (τ*|B.word w b-B.word w a|)/B.D := by ring
    _ ≤ _ := (div_le_iff₀ hD).mpr (by nlinarith only [hh'])

end Branches

export Branches (word dw word_append word_maps word_deriv
  word_cont dw_nonzero dw_upper secant word_contract
  word_orient word_inj C D C_nonneg
  C_identity log_distortion distortion interval_distortion ratio_transport)

end SignedDistortion
end
