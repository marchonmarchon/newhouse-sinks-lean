import NonlinearPass

/-!
# Dominant rank-one part of the derivative of a nonlinear passage

Propagation of two weighted cones gives the limiting entrance covector
and exit direction. Sectional dissipation controls their complementary
derivative even after multiplication by the large unstable coefficient.
-/

noncomputable section
open Set Metric Function Filter Topology
namespace Newhouse.SaddleBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E × ℝ → E × ℝ} (H : SaddleBlock f)
variable {n : ℕ} {z : E × ℝ}

/-- The whole orbit segment lies in the chart. -/
def Inside (f : E × ℝ → E × ℝ) (n : ℕ) (z : E × ℝ) :=
  ∀ i ≤ n, ‖f^[i] z‖ ≤ 1

omit [NormedSpace ℝ E] in
theorem Inside.init (h : Inside f (n+1) z) : Inside f n z :=
  fun i hi => h i (hi.trans (Nat.le_succ _))

omit [NormedSpace ℝ E] in
theorem Inside.tail (h : Inside f (n+1) z) : Inside f n (f z) :=
  fun i hi => h (i+1) (Nat.succ_le_succ hi)

omit [NormedSpace ℝ E] in
theorem Inside.start (h : Inside f n z) : ‖z‖ ≤ 1 := h 0 (Nat.zero_le _)

theorem exit_bound (h : Inside f n z) : ‖(f^[n] z).1‖ ≤ H.s ^ n := by
  induction n with
  | zero => simpa using (box.mp h.start).1
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ']
    exact (H.axes (h n (Nat.le_succ _))).1.trans
      (mul_le_mul_of_nonneg_left (ih h.init) H.hs)

theorem entry_bound (h : Inside f n z) : ‖z.2‖ ≤ H.b ^ n := by
  induction n generalizing z with
  | zero => simpa using (box.mp h.start).2
  | succ n ih =>
    rw [pow_succ']
    exact (H.axis_backward h.start).trans (mul_le_mul_of_nonneg_left (ih h.tail) H.hb)

include H in
theorem differentiable (h : Inside f n z) : DifferentiableAt ℝ (f^[n]) z := by
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (H.diff _ (h n (Nat.le_succ _))).comp z (ih h.init)

theorem norm_bound (h : Inside f n z) : ‖fderiv ℝ (f^[n]) z‖ ≤ H.L ^ n := by
  induction n with
  | zero => simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E × ℝ)
  | succ n ih =>
    rw [iterate_succ',fderiv_comp z (H.diff _ (h n (Nat.le_succ _)))
      (H.differentiable h.init),pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (H.bound _ (h n (Nat.le_succ _))) (ih h.init) (norm_nonneg _) H.hL)

/-- A vector sent into the stable coordinate plane starts in a narrow
cone. On that cone the whole passage contracts at the stable rate. -/
theorem kernel (h : Inside f n z) (v : E × ℝ) (hv : (fderiv ℝ (f^[n]) z v).2 = 0) :
    ‖v.2‖ ≤ H.b ^ n * ‖v.1‖ ∧ ‖fderiv ℝ (f^[n]) z v‖ ≤ H.s ^ n * ‖v.1‖ := by
  induction n generalizing z v with
  | zero =>
    simp at hv
    simp [Prod.norm_def, hv]
  | succ n ih =>
    let w := fderiv ℝ f z v
    have heq : fderiv ℝ (f^[n+1]) z v = fderiv ℝ (f^[n]) (f z) w := by
      rw [iterate_succ, fderiv_comp z (H.differentiable h.tail) (H.diff z h.start)]
      rfl
    rw [heq] at hv ⊢
    obtain ⟨ht,hu⟩ := ih h.tail w hv
    have hw : ‖w.1‖ ≤ H.s * ‖v‖ := by
      refine (H.stable z h.start v).trans (mul_le_mul_of_nonneg_left ?_ H.hs)
      rw [Prod.norm_def]
      exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (box.mp h.start).1)
    have hb : ‖v.2‖ ≤ H.b ^ (n+1) * ‖v‖ := by
      rw [pow_succ',mul_assoc]
      refine (H.backward (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (H.unstable z h.start v)).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) H.hb)
      · have hh : ‖z.2‖ ≤ H.b^n := by
          exact (H.entry_bound h).trans (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg H.hb _) H.hb1.le)
        exact mul_le_mul hh (by rw [Prod.norm_def]; exact le_max_left _ _)
          (norm_nonneg _) (pow_nonneg H.hb _)
      · exact ht.trans (mul_le_mul_of_nonneg_left (hw.trans (mul_le_of_le_one_left
          (norm_nonneg _) H.hl.le)) (pow_nonneg H.hb _))
    have hn : ‖v‖ = ‖v.1‖ := by
      rw [Prod.norm_def]
      apply max_eq_left
      by_contra! hlt
      rw [Prod.norm_def,max_eq_right hlt.le] at hb
      exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left
        ((norm_nonneg _).trans_lt hlt) (pow_lt_one₀ H.hb H.hb1 (Nat.succ_ne_zero _)))
    rw [hn] at hb hw
    refine ⟨hb,hu.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (pow_nonneg H.hs _)

/-- The vertical tangent never vanishes. Its slope at the exit is
exponentially small, regardless of the sign of the unstable multiplier. -/
theorem vertical (h : Inside f n z) :
    let w := fderiv ℝ (f^[n]) z (0,1)
    w.2 ≠ 0 ∧ ‖w.1‖ ≤ H.s ^ n * ‖w.2‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let v := fderiv ℝ (f^[n]) z (0,1)
    let w := fderiv ℝ f (f^[n] z) v
    have heq : fderiv ℝ (f^[n+1]) z (0,1) = w := by
      rw [iterate_succ', fderiv_comp z (H.diff _ (h n (Nat.le_succ _)))
        (H.differentiable h.init)]
      rfl
    rw [heq]
    obtain ⟨hne,hs⟩ := ih h.init
    have hz := h n (Nat.le_succ _)
    have hw : ‖v.2‖ ≤ ‖w.2‖ := by
      have hle := H.backward (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (H.unstable _ hz v)
      change ‖v.2‖ ≤ H.b * max _ ‖w.2‖ at hle
      by_contra! hlt
      have hsmall : ‖(f^[n] z).2‖ * ‖v.1‖ ≤ ‖v.2‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) (box.mp hz).2).trans
          (hs.trans (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ H.hs H.hl.le)))
      exact (not_lt_of_ge hle) ((mul_le_mul_of_nonneg_left
        (max_le hsmall hlt.le) H.hb).trans_lt
          (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) H.hb1))
    refine ⟨norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_le hw), ?_⟩
    rw [pow_succ',mul_assoc]
    refine (H.stable _ hz v).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) H.hs)
    · exact hs.trans (mul_le_mul_of_nonneg_left hw (pow_nonneg H.hs _))
    · exact mul_le_mul (H.exit_bound h.init) hw (norm_nonneg _) (pow_nonneg H.hs _)

private theorem limit_bound {X : Type*} [NormedAddCommGroup X]
    {g : ℕ → X} {x : X} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, ‖g n - x‖ ≤ r ^ n) : Tendsto g atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_eq_norm]; exact h i)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)

include H in
/-- The derivative of any long passage admits a dominant rank-one
decomposition, uniformly over all choices of endpoints. -/
theorem rankProfile (p : ℕ → E × ℝ) (hp : ∀ n, Inside f n (p n)) :
    Nonempty (RankProfile (fun n => fderiv ℝ (f^[n]) (p n))
      (ContinuousLinearMap.snd ℝ E ℝ) (0,1)) := by
  let J (n) := fderiv ℝ (f^[n]) (p n)
  let y : E × ℝ := (0,1)
  let π := ContinuousLinearMap.snd ℝ E ℝ
  let t (n) := (J n y).2
  let m (n) := (t n)⁻¹ • π.comp (J n)
  let u (n) := (t n)⁻¹ • J n y
  let P (n) := J n - (m n).smulRight (J n y)
  have ht (n) : t n ≠ 0 := (H.vertical (hp n)).1
  have hsplit (n) (v : E × ℝ) :
      ‖(m n - π) v‖ ≤ H.b ^ n * ‖v‖ ∧ ‖P n v‖ ≤ H.s ^ n * ‖v‖ := by
    let w := v - (m n v) • y
    have hf : w.1 = v.1 := by simp [w,y]
    have hw : (J n w).2 = 0 := by
      rw [show w = v - (m n v) • y from rfl,map_sub,map_smul]
      change (J n v).2 - ((t n)⁻¹ * (J n v).2) * t n = 0
      field_simp [ht n]
      ring
    have hk := H.kernel (hp n) w hw
    have hfst : ‖w.1‖ ≤ ‖v‖ := by rw [hf,Prod.norm_def]; exact le_max_left _ _
    constructor
    · have hw' : ‖(m n - π) v‖ = ‖w.2‖ := by
        change ‖m n v - v.2‖ = _
        rw [norm_sub_rev]
        simp [w,y]
      rw [hw']
      exact hk.1.trans (mul_le_mul_of_nonneg_left hfst (pow_nonneg H.hb _))
    · have he : P n v = J n w := by
        simp [P,w]
      rw [he]
      exact hk.2.trans (mul_le_mul_of_nonneg_left hfst (pow_nonneg H.hs _))
  have hP (n) : ‖P n‖ ≤ H.s ^ n :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg H.hs _) (fun v => (hsplit n v).2)
  have htbound (n) : ‖t n‖ ≤ H.L ^ n := by
    have hle : ‖t n‖ ≤ ‖J n y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    refine hle.trans (((J n).le_opNorm _).trans ?_)
    have hy : ‖y‖ = 1 := by simp [y, Prod.norm_def]
    rw [hy,mul_one]
    exact H.norm_bound (hp n)
  refine ⟨⟨P,t,m,u,?_,?_,?_,?_,?_⟩⟩
  · apply limit_bound H.hs H.hl
    intro n
    rw [sub_zero]
    exact hP n
  · apply limit_bound (mul_nonneg H.hs H.hL) H.diss
    intro n
    rw [sub_zero,norm_smul,mul_pow,mul_comm (H.s^n)]
    exact mul_le_mul (htbound n) (hP n) (norm_nonneg _) (pow_nonneg H.hL _)
  · apply limit_bound H.hb H.hb1
    intro n
    exact ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg H.hb _) (fun v => (hsplit n v).1)
  · apply limit_bound H.hs H.hl
    intro n
    have hu : (u n).2 = 1 := inv_mul_cancel₀ (ht n)
    rw [Prod.norm_def,Prod.snd_sub,Prod.fst_sub,hu]
    change max ‖(u n).1 - 0‖ ‖(1:ℝ)-1‖ ≤ _
    rw [sub_zero,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    change ‖(t n)⁻¹ • (J n y).1‖ ≤ _
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (ht n)),mul_comm]
    exact (H.vertical (hp n)).2
  · refine Eventually.of_forall fun n v => ?_
    change J n v = J n v - (m n v) • (J n y) + (t n * m n v) • (t n)⁻¹ • J n y
    rw [smul_smul,mul_comm (t n),mul_assoc,mul_inv_cancel₀ (ht n),mul_one,sub_add_cancel]

include H in
/-- The prescribed stable entrance coordinate and unstable exit
coordinate determine a nonlinear passage of every length, whose
derivatives satisfy the profile used for the transition correction. -/
theorem passages [CompleteSpace E] (a : E) (v : ℝ) (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∃ p : ℕ → E × ℝ,
      (∀ n, (p n).1 = a ∧ (f^[n] (p n)).2 = v ∧ Inside f n (p n)) ∧
      Tendsto p atTop (𝓝 (a,0)) ∧
      Tendsto (fun n => f^[n] (p n)) atTop (𝓝 (0,v)) ∧
      Nonempty (RankProfile (fun n => fderiv ℝ (f^[n]) (p n))
        (ContinuousLinearMap.snd ℝ E ℝ) (0,1)) := by
  choose p hp using H.mixed a v ha hv
  refine ⟨p,hp,?_,?_,H.rankProfile p (fun n => (hp n).2.2)⟩
  · apply limit_bound H.hb H.hb1
    intro n
    simpa [Prod.norm_def, (hp n).1] using H.entry_bound (z := p n) (n := n) (hp n).2.2
  · apply limit_bound H.hs H.hl
    intro n
    simpa [Prod.norm_def, (hp n).2.1] using H.exit_bound (z := p n) (n := n) (hp n).2.2

end Newhouse.SaddleBlock

