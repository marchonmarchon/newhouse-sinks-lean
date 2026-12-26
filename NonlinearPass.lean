import RankProfile
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Nonlinear local passage through a straightened saddle

Work in a unit box after rescaling. The off-diagonal entries of the
derivative vanish to first order on the two invariant axes. A fixed
point solves simultaneously for the orbit between the prescribed
stable entrance coordinate and the prescribed unstable exit coordinate.
No inverse branch or iterate estimates are assumed.
-/

noncomputable section
open Set Metric Function Filter Topology
namespace Newhouse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-step block bounds in the maximum norm. The signed constant β
approximates the inverse unstable multiplier. The two weighted maxima allow
the coupling coefficients to be nonzero off the invariant axes. -/
structure SaddleBlock (f : E × ℝ → E × ℝ) where
  s : ℝ
  L : ℝ
  e : ℝ
  β : ℝ
  hs : 0 ≤ s
  hl : s < 1
  hL : 0 ≤ L
  diss : s * L < 1
  he : 0 ≤ e
  hβ : β ≠ 0
  strict : e + |β| < 1
  xaxis : ∀ y : ℝ, ‖y‖ ≤ 1 → (f (0,y)).1 = 0
  yaxis : ∀ x : E, ‖x‖ ≤ 1 → (f (x,0)).2 = 0
  diff : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℝ f z
  bound : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ f z‖ ≤ L
  stable : ∀ z, ‖z‖ ≤ 1 → ∀ v : E × ℝ, ‖(fderiv ℝ f z v).1‖ ≤
    s * max ‖v.1‖ (‖z.1‖ * ‖v.2‖)
  unstable : ∀ z, ‖z‖ ≤ 1 → ∀ v : E × ℝ, ‖v.2 - β * (fderiv ℝ f z v).2‖ ≤
    e * max ‖v.2‖ (‖z.2‖ * ‖v.1‖)

namespace SaddleBlock
variable {f : E × ℝ → E × ℝ} (H : SaddleBlock f)

def b := H.e + |H.β|
theorem hb : 0 ≤ H.b := add_nonneg H.he (abs_nonneg _)
theorem hb1 : H.b < 1 := H.strict

def res (z : E × ℝ) := z.2 - H.β * (f z).2

omit [NormedSpace ℝ E] in
theorem box {z : E × ℝ} : ‖z‖ ≤ 1 ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]

theorem lips {z w : E × ℝ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(f z).1 - (f w).1‖ ≤ H.s * ‖z-w‖ ∧
    ‖H.res z - H.res w‖ ≤ H.e * ‖z-w‖ := by
  have hzs : z ∈ closedBall 0 1 := by simpa using hz
  have hws : w ∈ closedBall 0 1 := by simpa using hw
  constructor
  · refine (convex_closedBall (0 : E × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (f := fun a => (f a).1) (𝕜 := ℝ)
      (fun a ha => (H.diff a (by simpa using ha)).fst) ?_ hws hzs
    intro a ha
    have h : ‖a‖ ≤ 1 := by simpa using ha
    rw [((H.diff a h).hasFDerivAt.fst).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ H.hs fun v => (H.stable a h v).trans ?_
    rw [Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (mul_le_of_le_one_left (norm_nonneg _) (box.mp h).1)) H.hs
  · have d (a : E × ℝ) (ha : a ∈ closedBall 0 1) :
        HasFDerivAt H.res
          (ContinuousLinearMap.snd ℝ E ℝ -
            H.β • ((ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ f a))) a :=
      hasFDerivAt_snd.sub (((H.diff a (by simpa using ha)).hasFDerivAt.snd).const_smul H.β)
    refine (convex_closedBall (0 : E × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (d a ha).differentiableAt) ?_ hws hzs
    intro a ha
    have h : ‖a‖ ≤ 1 := by simpa using ha
    rw [(d a ha).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ H.he fun v => (H.unstable a h v).trans ?_
    rw [Prod.norm_def, max_comm ‖v.1‖]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (mul_le_of_le_one_left (norm_nonneg _) (box.mp h).2)) H.he

theorem axes {z : E × ℝ} (hz : ‖z‖ ≤ 1) :
    ‖(f z).1‖ ≤ H.s * ‖z.1‖ ∧ ‖H.res z‖ ≤ H.e * ‖z.2‖ := by
  obtain ⟨hx,hy⟩ := box.mp hz
  constructor
  · have h := (H.lips hz (w := (0,z.2)) (box.mpr ⟨by simp, hy⟩)).1
    rw [H.xaxis z.2 hy, sub_zero, Prod.norm_def] at h
    simpa using h
  · have h := (H.lips hz (w := (z.1,0)) (box.mpr ⟨hx, by simp⟩)).2
    rw [Prod.norm_def] at h
    simpa [res, H.yaxis z.1 hx] using h

theorem backward {a y c : ℝ} (hc : 0 ≤ c)
    (h : ‖a - H.β * y‖ ≤ H.e * max ‖a‖ c) :
    ‖a‖ ≤ H.b * max c ‖y‖ := by
  have h' : ‖a‖ ≤ H.b * max ‖a‖ (max c ‖y‖) := by
    rw [← max_assoc]
    calc
      ‖a‖ = ‖(a - H.β*y) + H.β*y‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - H.β*y‖ + ‖H.β*y‖ := norm_add_le _ _
      _ ≤ H.e * max (max ‖a‖ c) ‖y‖ + |H.β| * max (max ‖a‖ c) ‖y‖ := by
        rw [norm_mul, Real.norm_eq_abs H.β]
        exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) H.he))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = _ := (add_mul _ _ _).symm
  rcases le_or_gt ‖a‖ (max c ‖y‖) with hle|hlt
  · rwa [max_eq_right hle] at h'
  rw [max_eq_left hlt.le] at h'
  exact False.elim ((not_lt_of_ge h') (mul_lt_of_lt_one_left
    (lt_of_le_of_lt (hc.trans (le_max_left _ _)) hlt) H.hb1))

theorem axis_backward {z : E × ℝ} (h : ‖z‖ ≤ 1) : ‖z.2‖ ≤ H.b * ‖(f z).2‖ := by
  simpa using H.backward (a := z.2) (y := (f z).2) (c := 0) le_rfl
    (by simpa [res] using (H.axes h).2)

section Boundary

private abbrev UnitBox (E : Type*) [NormedAddCommGroup E] :=
  ↥(closedBall (0 : E × ℝ) 1)
private abbrev Path (E : Type*) [NormedAddCommGroup E] :=
  BoundedContinuousFunction ℕ (UnitBox E)

omit [NormedSpace ℝ E] in
private theorem unit (x : UnitBox E) : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.property

private theorem step {z : E × ℝ} (hz : ‖z‖ ≤ 1) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    ‖H.res z + H.β*t‖ ≤ 1 := by
  calc
    _ ≤ ‖H.res z‖ + ‖H.β*t‖ := norm_add_le _ _
    _ ≤ H.e*1 + |H.β| * 1 := by
      rw [norm_mul, Real.norm_eq_abs H.β]
      exact add_le_add ((H.axes hz).2.trans (mul_le_mul_of_nonneg_left
        (box.mp hz).2 H.he)) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    _ ≤ 1 := by simpa using H.strict.le

private def update (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (n : ℕ) (z : Path E) : Path E :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun i => ⟨(if i = 0 then a else (f (z (i-1)).val).1,
      if i < n then H.res (z i).val + H.β * (z (i+1)).val.2 else v), by
        rw [mem_closedBall,dist_zero_right]
        apply box.mpr
        constructor
        · dsimp
          split
          · exact ha
          · exact (H.axes (unit (z (i-1)))).1.trans
              ((mul_le_of_le_one_right H.hs (box.mp (unit _)).1).trans H.hl.le)
        · dsimp
          split
          · exact H.step (unit _) (box.mp (unit _)).2
          · exact hv⟩) 2 (by
    intro i j
    have h (x y : UnitBox E) : dist x y ≤ 2 := by
      change dist x.val y.val ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [unit x,unit y])
    exact h _ _)

variable [CompleteSpace E]

include H
/-- Prescribe x at time 0 and y at time n. A single fixed point on
bounded sequences supplies both coordinates at all intermediate times. -/
theorem mixed (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ∃ z : E × ℝ, z.1 = a ∧ (f^[n] z).2 = v ∧ ∀ i ≤ n, ‖f^[i] z‖ ≤ 1 := by
  let k : NNReal := ⟨max H.s H.b, H.hs.trans (le_max_left _ _)⟩
  let U := H.update a v ha hv n
  have hu : ContractingWith k U := by
    refine ⟨max_lt H.hl H.hb1, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro i
    have hd (j) : ‖(z j).val - (w j).val‖ ≤ dist z w := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) j
    change dist (U z i).val (U w i).val ≤ _
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    apply max_le
    · by_cases hi : i = 0
      · simp [U,update,hi,mul_nonneg k.coe_nonneg dist_nonneg]
      · simp [U,update,hi]
        exact (H.lips (unit _) (unit _)).1.trans
          (mul_le_mul (le_max_left _ _) (hd _) (norm_nonneg _) k.coe_nonneg)
    · by_cases hi : i < n
      · change ‖(if i < n then H.res (z i).val + H.β * (z (i+1)).val.2 else v) - (if i < n then H.res (w i).val + H.β * (w (i+1)).val.2 else v)‖ ≤ _
        rw [if_pos hi,if_pos hi]
        rw [add_sub_add_comm, ← mul_sub]
        refine (norm_add_le _ _).trans ?_
        have h₂ : ‖(z (i+1)).val.2 - (w (i+1)).val.2‖ ≤ dist z w := by
          have hh := hd (i+1)
          rw [Prod.norm_def] at hh
          exact (max_le_iff.mp hh).2
        rw [norm_mul, Real.norm_eq_abs H.β]
        calc
          _ ≤ H.e * dist z w + |H.β| * dist z w := add_le_add
            ((H.lips (unit _) (unit _)).2.trans (mul_le_mul_of_nonneg_left (hd _) H.he))
            (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
          _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right
                        (le_max_right _ _) dist_nonneg
      · simp [U,update,hi,mul_nonneg k.coe_nonneg dist_nonneg]
  letI : Nonempty (Path E) :=
    ⟨BoundedContinuousFunction.const ℕ ⟨0, mem_closedBall_self zero_le_one⟩⟩
  letI : CompleteSpace (UnitBox E) := isClosed_closedBall.completeSpace_coe
  let Z := ContractingWith.fixedPoint U hu
  let z := fun i => (Z i).val
  have fix : U Z = Z := hu.fixedPoint_isFixedPt
  have X (i) : (z i).1 = (if i = 0 then a else (f (z (i-1))).1) :=
    congrArg (fun w : Path E => (w i).val.1) fix.symm
  have Y (i) : (z i).2 = (if i < n then H.res (z i) + H.β * (z (i+1)).2 else v) :=
    congrArg (fun w : Path E => (w i).val.2) fix.symm
  have hiter (i) (hi : i ≤ n) : f^[i] (z 0) = z i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega)]
      apply Prod.ext
      · simpa using (X (i+1)).symm
      · have he := Y i
        rw [if_pos (show i < n from hi)] at he
        unfold res at he
        apply mul_left_cancel₀ H.hβ
        linarith
  exact ⟨z 0,by simpa using X 0,by rw [hiter _ le_rfl]; simpa using Y n,
    fun i hi => by rw [hiter _ hi]; exact unit _⟩

end Boundary

end SaddleBlock
end Newhouse

