import FlexRun
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex.Path

/-! Finite products split into a strongly contracting term and an explicit rank-one term.
The vertical expansion times the contracting error also decays for the sharper bounds
supplied by the first derivative on the two slabs. -/
variable (R : Path)

theorem reverse_bound (n : ℕ) : ∀ i ≤ n, ‖(R.scale n)⁻¹ • R.vec i‖ ≤ 1 := by
  have hm : Monotone R.scale := by
    apply monotone_nat_of_le_succ
    intro i
    rw [scale]
    exact le_mul_of_one_le_right (R.pos i).le
      (by linarith [(vert_bound (R.ok i) (R.unit i)).1])
  intro i hi
  rw [vec,norm_smul,norm_smul,norm_axis (R.unit i),mul_one,norm_inv,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (R.pos n),abs_of_pos (R.pos i),
    inv_mul_le_iff₀ (R.pos n),mul_one]
  exact hm hi

theorem run_axis (n : ℕ) : R.run (0,1) n = R.vec n := by
  induction n with
  | zero => simp [run,vec,scale,dir,axis]
  | succ n ih => rw [run,ih,R.next]

lemma horizontal_prefix {z : Plane} {n : ℕ} (h : |(R.run z n).2| ≤ |(R.run z n).1|) :
    ∀ i ≤ n, |(R.run z i).2| ≤ |(R.run z i).1| := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    exact this.symm ▸ h
  | succ n ih =>
    intro i hi
    by_cases he : i = n+1
    · exact he.symm ▸ h
    apply ih _ i (by omega)
    rw [run] at h
    have hp := (horizontal (R.ok n) (show (0:ℝ) ≤ 1 by norm_num) le_rfl (R.run z n)
      (by rw [one_mul]; exact h)).1
    linarith [abs_nonneg (R.run z n).1]

lemma sharp_step {A : Op} (h : ‖A - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000)
    {z : Plane} (hz : |(A z).2| ≤ |(A z).1|) {d : ℝ} (hd : |d| ≤ 1) :
    ‖A z‖ ≤ 17/50*‖z‖ ∧ vert A d ≤ 51/20 := by
  have hx := (both h z).1
  change |(A z).1 - 1/3 * z.1| ≤ _ at hx
  have hx' := (abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hx)).2
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 1/3 by norm_num)] at hx'
  have hv := (both h (axis d)).2
  rw [norm_axis hd] at hv
  change |vert A d - 5/2 * 1| ≤ _ at hv
  constructor
  · have hfst : |z.1| ≤ ‖z‖ := norm_fst_le z
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_left hz]
    linarith [norm_nonneg z]
  · linarith [(abs_le.mp hv).2]

lemma sharp_long {n : ℕ}
    (hA : ∀ i < n, ‖R.A i - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000)
    {z : Plane} (hz : ‖z‖ = 1)
    (hc : ∀ i ≤ n, |(R.run z i).2| ≤ |(R.run z i).1|) :
    ‖R.run z n‖ ≤ (17/50:ℝ)^n ∧ R.scale n ≤ (51/20:ℝ)^n := by
  induction n with
  | zero => simp [run,hz,scale]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih (fun i hi => hA i (by omega)) (fun i hi => hc i (by omega))
    have hn := hc (n+1) le_rfl
    rw [run] at hn
    obtain ⟨hu,hv⟩ := sharp_step (hA n (by omega)) hn (R.unit n)
    rw [run,scale,pow_succ,pow_succ,mul_comm ((17/50:ℝ)^n)]
    exact ⟨hu.trans (mul_le_mul_of_nonneg_left hx (by norm_num)),
      mul_le_mul hy hv (by linarith [(vert_bound (R.ok n) (R.unit n)).1]) (by positivity)⟩

theorem rank (n : ℕ) (J : Op) (hJ : ∀ z, J z = R.run z n)
    (hA : ∀ i < n, ‖R.A i - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000) :
    ∃ (s : ℝ) (P : Op), |s| ≤ 1 ∧ (∀ i ≤ n, ‖R.run (1,s) i‖ ≤ 1) ∧
      ‖P‖ ≤ (41/100:ℝ)^n ∧ ‖R.scale n • P‖ ≤ (9/10:ℝ)^n ∧
      ∀ z : Plane, J z = P z + (R.scale n * (z.2 - s*z.1)) • axis (R.dir n) := by
  have he : J (0,1) = R.vec n := (hJ _).trans (R.run_axis n)
  let s := -(J (1,0)).2 / R.scale n
  have hzero : (R.run (1,s) n).2 = 0 := by
    rw [← hJ, show ((1,s) : Plane) = (1,0) + s • ((0,1) : Plane) by ext <;> simp,
      map_add,map_smul,he,vec]
    change (J (1,0)).2 + s * (R.scale n * 1) = 0
    rw [mul_one,show s * R.scale n = -(J (1,0)).2 from div_mul_cancel₀ _ (R.pos n).ne',
      add_neg_cancel]
  have hc := R.horizontal_prefix (z := (1,s)) (n := n) (by rw [hzero,abs_zero]; positivity)
  have hs : |s| ≤ 1 := by simpa [run] using hc 0 (Nat.zero_le _)
  have hz : ‖((1,s) : Plane)‖ = 1 := by
    simp [Prod.norm_def,Real.norm_eq_abs,max_eq_left hs]
  have hl (i : ℕ) (hi : i ≤ n) := R.sharp_long (n := i)
    (fun j hj => hA j (by omega)) hz (fun j hj => hc j (by omega))
  let P : Op := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (R.run (1,s) n)
  have hp (z : Plane) : P z = z.1 • R.run (1,s) n := rfl
  have hpn : ‖P‖ ≤ (17/50:ℝ)^n := by
    apply P.opNorm_le_bound (by positivity)
    intro z
    rw [hp,norm_smul,mul_comm]
    exact mul_le_mul (hl n le_rfl).1 (norm_fst_le z) (norm_nonneg _) (by positivity)
  refine ⟨s,P,hs,fun i hi => (hl i hi).1.trans (pow_le_one₀ (by norm_num) (by norm_num)),
    hpn.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.pos n)]
    apply (mul_le_mul (hl n le_rfl).2 hpn (norm_nonneg _) (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · intro z
    have hz' : z = z.1 • ((1,s) : Plane) + (z.2-s*z.1) • ((0,1) : Plane) := by
      ext <;> simp
      ring
    calc
      J z = J (z.1 • ((1,s) : Plane) + (z.2-s*z.1) • ((0,1) : Plane)) :=
        congrArg J hz'
      _ = _ := by
        rw [map_add,map_smul,map_smul,he,hp,hJ (1,s),vec,smul_smul,mul_comm _ (R.scale n)]
end LinkedHorseshoe.Flex.Path

