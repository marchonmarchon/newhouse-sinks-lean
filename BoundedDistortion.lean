import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LocalThickness

noncomputable section

/-! Uniform distortion for compositions of increasing smooth inverse branches
on [0,1]. The conclusion is independent of word length. -/
namespace BoundedDistortion
open Set

abbrev I : Set ℝ := Icc 0 1

structure Branches where
  f : Bool → ℝ → ℝ
  df : Bool → ℝ → ℝ
  ρ : ℝ
  L : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  L_nonneg : 0 ≤ L
  maps : ∀ b, MapsTo (f b) I I
  deriv : ∀ b x, x ∈ I → HasDerivAt (f b) (df b x) x
  pos : ∀ b x, x ∈ I → 0 < df b x
  upper : ∀ b x, x ∈ I → df b x ≤ ρ
  log_lip : ∀ b x y, x ∈ I → y ∈ I →
    |Real.log (df b x) - Real.log (df b y)| ≤ L * |x-y|

namespace Branches

variable (B : Branches)

def word : List Bool → ℝ → ℝ
  | [], x => x
  | b::w, x => B.f b (word w x)

def dword : List Bool → ℝ → ℝ
  | [], _ => 1
  | b::w, x => B.df b (B.word w x) * dword w x

theorem word_append (u v : List Bool) (x : ℝ) :
    B.word (u ++ v) x = B.word u (B.word v x) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [word,ih]

theorem word_maps (w : List Bool) {x : ℝ} (hx : x ∈ I) : B.word w x ∈ I := by
  induction w with
  | nil => exact hx
  | cons b w ih => exact B.maps b ih

theorem dword_pos (w : List Bool) {x : ℝ} (hx : x ∈ I) : 0 < B.dword w x := by
  induction w with
  | nil => norm_num [dword]
  | cons b w ih => exact mul_pos (B.pos b _ (B.word_maps w hx)) ih

theorem dword_upper (w : List Bool) {x : ℝ} (hx : x ∈ I) :
    B.dword w x ≤ B.ρ ^ w.length := by
  induction w with
  | nil => simp [dword]
  | cons b w ih =>
    simp only [dword,List.length_cons,pow_succ]
    calc
      B.df b (B.word w x) * B.dword w x ≤ B.ρ * B.dword w x :=
        mul_le_mul_of_nonneg_right (B.upper b _ (B.word_maps w hx)) (B.dword_pos w hx).le
      _ ≤ B.ρ * B.ρ ^ w.length := mul_le_mul_of_nonneg_left ih B.ρ_pos.le
      _ = B.ρ ^ w.length * B.ρ := mul_comm _ _

theorem word_deriv (w : List Bool) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (B.word w) (B.dword w x) x := by
  induction w with
  | nil => exact hasDerivAt_id x
  | cons b w ih => exact (B.deriv b _ (B.word_maps w hx)).comp x ih

theorem secant (w : List Bool) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ c ∈ I, B.word w b - B.word w a = B.dword w c * (b-a) := by
  have hi : Icc a b ⊆ I := fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have hc : ContinuousOn (B.word w) (Icc a b) := fun x hx =>
    (B.word_deriv w (hi hx)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (B.word w) (B.dword w) hab hc
    (fun x hx => B.word_deriv w (hi ⟨hx.1.le,hx.2.le⟩))
  exact ⟨c,hi ⟨hc'.1.le,hc'.2.le⟩,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

theorem word_strict (w : List Bool) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    B.word w a < B.word w b := by
  obtain ⟨c,hc,he⟩ := B.secant w ha hb hab
  apply sub_pos.mp
  rw [he]
  exact mul_pos (B.dword_pos w hc) (sub_pos.mpr hab)

theorem word_sub_le (w : List Bool) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    B.word w b - B.word w a ≤ B.ρ ^ w.length * (b-a) := by
  obtain ⟨c,hc,he⟩ := B.secant w ha hb hab
  rw [he]
  exact mul_le_mul_of_nonneg_right (B.dword_upper w hc) (sub_nonneg.mpr hab.le)

theorem word_contract (w : List Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |B.word w x - B.word w y| ≤ B.ρ ^ w.length * |x-y| := by
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_of_neg (sub_neg.mpr (B.word_strict w hx hy h)),abs_of_neg (sub_neg.mpr h)]
    have he := B.word_sub_le w hx hy h
    calc
      -(B.word w x - B.word w y) = B.word w y - B.word w x := by ring
      _ ≤ B.ρ ^ w.length * (y-x) := he
      _ = B.ρ ^ w.length * -(x-y) := by ring
  · subst y; simp
  · rw [abs_of_pos (sub_pos.mpr (B.word_strict w hy hx h)),abs_of_pos (sub_pos.mpr h)]
    exact B.word_sub_le w hy hx h

def C : ℝ := B.L/(1-B.ρ)
def D : ℝ := Real.exp B.C

theorem C_nonneg : 0 ≤ B.C := div_nonneg B.L_nonneg (by linarith [B.ρ_lt])

theorem C_identity : B.C * (1-B.ρ) = B.L :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr B.ρ_lt.ne')

/-- The geometric-series bound is obtained by induction, not assumed. -/
theorem log_distortion (w : List Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |Real.log (B.dword w x) - Real.log (B.dword w y)| ≤
      B.C * (1-B.ρ ^ w.length) * |x-y| := by
  induction w with
  | nil => simp [dword]
  | cons b w ih =>
    have hp := B.dword_pos w hx
    have hq := B.dword_pos w hy
    have hpx := B.word_maps w hx
    have hpy := B.word_maps w hy
    simp only [dword,List.length_cons,Real.log_mul (B.pos b _ hpx).ne' hp.ne',
      Real.log_mul (B.pos b _ hpy).ne' hq.ne']
    let a := Real.log (B.df b (B.word w x)) - Real.log (B.df b (B.word w y))
    let c := Real.log (B.dword w x) - Real.log (B.dword w y)
    have hA : |a| ≤ B.L * (B.ρ ^ w.length * |x-y|) :=
      (B.log_lip b _ _ hpx hpy).trans
        (mul_le_mul_of_nonneg_left (B.word_contract w hx hy) B.L_nonneg)
    have hsum : B.L * B.ρ ^ w.length + B.C * (1-B.ρ ^ w.length) =
        B.C * (1-B.ρ ^ (w.length+1)) := by
      rw [← B.C_identity, pow_succ]
      ring
    calc
      _ = |a+c| := by dsimp [a,c]; congr 1; ring
      _ ≤ |a|+|c| := abs_add_le _ _
      _ ≤ B.L * (B.ρ ^ w.length * |x-y|) +
          B.C * (1-B.ρ ^ w.length) * |x-y| := add_le_add hA ih
      _ = B.C * (1-B.ρ ^ (w.length+1)) * |x-y| := by
        rw [← hsum]; ring

theorem distortion (w : List Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    B.dword w x ≤ B.D * B.dword w y := by
  have hxy : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hp : 0 ≤ B.ρ ^ w.length := pow_nonneg B.ρ_pos.le _
  have hp' : B.ρ ^ w.length ≤ 1 := by
    exact pow_le_one₀ B.ρ_pos.le B.ρ_lt.le
  have hC := B.C_nonneg
  have hh : Real.log (B.dword w x) - Real.log (B.dword w y) ≤ B.C := calc
    _ ≤ |Real.log (B.dword w x) - Real.log (B.dword w y)| := le_abs_self _
    _ ≤ B.C * (1-B.ρ ^ w.length) * |x-y| := B.log_distortion w hx hy
    _ ≤ B.C * (1-B.ρ ^ w.length) * 1 :=
      mul_le_mul_of_nonneg_left hxy (mul_nonneg hC (sub_nonneg.mpr hp'))
    _ ≤ B.C := by
      rw [mul_one]
      simpa using mul_le_mul_of_nonneg_left (show 1-B.ρ ^ w.length ≤ 1 by linarith) hC
  have hlog : Real.log (B.dword w x) ≤ B.C + Real.log (B.dword w y) := by linarith
  have he := Real.exp_le_exp.mpr hlog
  simpa only [D,Real.exp_add,Real.exp_log (B.dword_pos w hx),Real.exp_log (B.dword_pos w hy)] using he

/-- Distortion of secants on *any* two positive-length subintervals. -/
theorem interval_distortion (w : List Bool) {a b c d : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hcd : c < d) :
    (B.word w b - B.word w a) * (d-c) ≤
      B.D * (B.word w d - B.word w c) * (b-a) := by
  obtain ⟨x,hx,he⟩ := B.secant w ha hb hab
  obtain ⟨y,hy,hf⟩ := B.secant w hc hd hcd
  rw [he,hf]
  calc
    B.dword w x * (b-a) * (d-c) ≤ (B.D * B.dword w y) * (b-a) * (d-c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (B.distortion w hx hy)
        (sub_nonneg.mpr hab.le)) (sub_nonneg.mpr hcd.le)
    _ = B.D * (B.dword w y * (d-c)) * (b-a) := by ring

/-- A positive first derivative with a bounded second derivative supplies
 the log-derivative Lipschitz hypothesis. -/
theorem log_lip_of_second_derivative (f df : ℝ → ℝ) (m K : ℝ)
    (hm : 0 < m) (hK : 0 ≤ K)
    (hlower : ∀ x ∈ I, m ≤ f x)
    (hderiv : ∀ x ∈ I, HasDerivAt f (df x) x)
    (hupper : ∀ x ∈ I, |df x| ≤ K)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |Real.log (f x) - Real.log (f y)| ≤ (K/m)*|x-y| := by
  have hpos (t : ℝ) (ht : t ∈ I) : 0 < f t := hm.trans_le (hlower t ht)
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun z => Real.log (f z)) (df t / f t) t :=
    (hderiv t ht).log (hpos t ht).ne'
  have hbound (t : ℝ) (ht : t ∈ I) : |df t / f t| ≤ K/m := by
    rw [abs_div,abs_of_pos (hpos t ht)]
    apply (div_le_div_iff₀ (hpos t ht) hm).mpr
    exact (mul_le_mul_of_nonneg_right (hupper t ht) hm.le).trans
      (mul_le_mul_of_nonneg_left (hlower t ht) hK)
  have hordered (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
      |Real.log (f b) - Real.log (f a)| ≤ (K/m)*(b-a) := by
    have hi : Icc a b ⊆ I := fun t ht => ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    have hcont : ContinuousOn (fun z => Real.log (f z)) (Icc a b) :=
      fun t ht => (hd t (hi ht)).continuousAt.continuousWithinAt
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun z => Real.log (f z))
      (fun t => df t / f t) hab hcont (fun t ht => hd t (hi ⟨ht.1.le,ht.2.le⟩))
    have he' := ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm
    rw [he',abs_mul,abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hbound c (hi ⟨hc.1.le,hc.2.le⟩)) (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm (Real.log (f x)) (Real.log (f y)),abs_sub_comm x y,
      abs_of_pos (sub_pos.mpr h)]
    exact hordered x y hx hy h
  · subst y; simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hordered y x hy hx h

end Branches

export Branches (word dword word_append word_maps dword_pos
  dword_upper word_deriv secant word_strict word_sub_le
  word_contract C D C_nonneg C_identity
  log_distortion distortion interval_distortion log_lip_of_second_derivative)

end BoundedDistortion

end
