import FlexField
import FlexCode

/-!
# Finite orbit segments joining two independent symbolic tails

A constant terminal branch supplies the final unstable coordinate.
All preceding equations are those of the original system. An explicit
cylinder estimate gives convergence from both ends.
-/

noncomputable section
open Function Set Filter Topology CrossHorseshoe
namespace LinkedHorseshoe.Flex

private def terminal (C : System) (v : I) : CrossForm I I (Option Bool) where
  stable b z := match b with
    | some i => C.stable i z
    | none => v
  unstable b z := match b with
    | some i => C.unstable i z
    | none => v
  k := C.k
  strict := C.strict
  stableLip := by
    rintro (_ | i)
    · exact LipschitzWith.of_dist_le_mul (fun x y =>
        (dist_self v).le.trans (mul_nonneg C.k.coe_nonneg dist_nonneg))
    · exact C.stableLip i
  unstableLip := by
    rintro (_ | i)
    · exact LipschitzWith.of_dist_le_mul (fun x y =>
        (dist_self v).le.trans (mul_nonneg C.k.coe_nonneg dist_nonneg))
    · exact C.unstableLip i
  D := C.D
  D_nonneg := C.D_nonneg
  bounded := C.bounded

/-- Prescribing the initial horizontal and final vertical coordinates
is possible for every word, including the empty word. -/
theorem finite_segment (C : System) (w : Code) (a v : I) (n : ℕ) :
    ∃ z : ℕ → Pt, (z 0).1 = a ∧ (z n).2 = v ∧
      ∀ i < n, (z (i+1)).1 = C.stable (w i) ((z i).1, (z (i+1)).2) ∧
        (z i).2 = C.unstable (w i) ((z i).1, (z (i+1)).2) := by
  let t := fun i => if i < n then some (w i) else none
  let B := terminal C v
  refine ⟨B.forwardCode t a, B.forward_initial t a, ?_, ?_⟩
  · have h := (B.forward_equations t a n).2
    rw [show t n = none from if_neg (lt_irrefl n)] at h
    exact h
  · intro i hi
    have h := B.forward_equations t a i
    rw [show t i = some (w i) from if_pos hi] at h
    exact h

/-- No terminal condition is required for this one-sided estimate.
The comparison only uses equations up to time i+m. -/
theorem finite_cylinder (C : System) (s : Code) (a : I) (z : ℕ → Pt)
    (h₀ : (z 0).1 = a) (m i : ℕ)
    (h : ∀ j < i+m, (z (j+1)).1 = C.stable (s j) ((z j).1, (z (j+1)).2) ∧
      (z j).2 = C.unstable (s j) ((z j).1, (z (j+1)).2)) :
    dist (z i) (C.forwardCode s a i) ≤ C.D * (C.k : ℝ)^m := by
  induction m generalizing i with
  | zero => simpa only [pow_zero, mul_one] using C.bounded (z i) (C.forwardCode s a i)
  | succ m ih =>
    have hi := ih i (fun j hj => h j (by omega))
    have hp := ih (i+1) (fun j hj => h j (by omega))
    rw [show C.D * (C.k : ℝ)^(m+1) = (C.k : ℝ) * (C.D * (C.k : ℝ)^m) by
      rw [pow_succ]; ring, Prod.dist_eq]
    apply max_le
    · cases i with
      | zero =>
        rw [h₀, C.forward_initial, dist_self]
        exact mul_nonneg C.k.coe_nonneg (mul_nonneg C.D_nonneg (pow_nonneg C.k.coe_nonneg _))
      | succ i =>
        have hm := ih i (fun j hj => h j (by omega))
        rw [(h i (by omega)).1, (C.forward_equations s a i).1]
        exact ((C.stableLip (s i)).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (mixed_dist hm hi) C.k.coe_nonneg)
    · rw [(h i (by omega)).2, (C.forward_equations s a i).2]
      exact ((C.unstableLip (s i)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (mixed_dist hi hp) C.k.coe_nonneg)

private theorem segment_limit (C : System) (s : Code) (a : I)
    (sm : (C.k : ℝ) ≤ 1/2) (z : ℕ → ℕ → Pt) (h₀ : ∀ n, (z n 0).1 = a)
    (h : ∀ n j, 2*j+1 < n →
      (z n (j+1)).1 = C.stable (s j) ((z n j).1, (z n (j+1)).2) ∧
      (z n j).2 = C.unstable (s j) ((z n j).1, (z n (j+1)).2))
    (i : ℕ) : Tendsto (fun n => z n i) atTop (𝓝 (C.forwardCode s a i)) := by
  have hpow : Tendsto (fun m : ℕ => C.D * (C.k : ℝ)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one C.k.coe_nonneg
        (sm.trans_lt (by norm_num))).const_mul C.D
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := (hpow.eventually_lt_const hε).exists
  filter_upwards [eventually_gt_atTop (2*(i+m))] with n hn
  exact (finite_cylinder C s a (z n) (h₀ n) m i
    (fun j hj => h n j (by omega))).trans_lt hm

/-- A finite passage with independent prescribed codes at its two ends.
Both endpoint coordinates are exact, while all fixed finite portions
converge to their respective infinite coded trajectories. -/
theorem finite_passages_with_ends (C : System) (s t : Code) (a v : I) (sm : (C.k : ℝ) ≤ 1/2) :
    ∃ (z : ℕ → ℕ → Pt) (w : ℕ → ℕ → Bool),
      (∀ n i, i < n →
        (z n (i+1)).1 = C.stable (w n i) ((z n i).1, (z n (i+1)).2) ∧
        (z n i).2 = C.unstable (w n i) ((z n i).1, (z n (i+1)).2)) ∧
      (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (C.forwardCode s a i))) ∧
      (∀ i, Tendsto (fun n => (z n (n-i)).swap) atTop (𝓝 (C.dual.forwardCode t v i))) ∧
      (∀ i, ∀ᶠ n in atTop, w n i = s i ∧ w n (n-1-i) = t i) ∧
      ∀ n, (z n 0).1 = a ∧ (z n n).2 = v := by
  let w := fun (n i : ℕ) => if 2*i+1 < n then s i else t (n-1-i)
  choose z h₀ h₁ hstep using fun n => finite_segment C (w n) a v n
  have hw (n i : ℕ) (hi : 2*i+1 < n) : w n i = s i ∧ w n (n-1-i) = t i := by
    unfold w
    rw [if_pos hi, if_neg (show ¬ 2*(n-1-i)+1 < n by omega),
      show n-1-(n-1-i) = i by omega]
    exact ⟨rfl, rfl⟩
  refine ⟨z, w, hstep, ?_, ?_, fun i =>
    (eventually_gt_atTop (2*i+1)).mono (fun n hn => hw n i hn),
    fun n => ⟨h₀ n, h₁ n⟩⟩
  · apply segment_limit C s a sm z h₀
    intro n j hj
    have h := hstep n j (by omega)
    rw [(hw n j hj).1] at h
    exact h
  · apply segment_limit C.dual t v sm (fun n i => (z n (n-i)).swap) h₁
    intro n j hj
    have h := hstep n (n-1-j) (by omega)
    rw [(hw n j hj).2, show n-1-j+1 = n-j by omega] at h
    rw [show n-(j+1) = n-1-j by omega]
    exact ⟨h.2, h.1⟩

/-- The two limits and eventual symbol identities without the auxiliary
boundary constraints. -/
theorem finite_passages (C : System) (s t : Code) (a v : I) (sm : (C.k : ℝ) ≤ 1/2) :
    ∃ (z : ℕ → ℕ → Pt) (w : ℕ → ℕ → Bool),
      (∀ n i, i < n →
        (z n (i+1)).1 = C.stable (w n i) ((z n i).1, (z n (i+1)).2) ∧
        (z n i).2 = C.unstable (w n i) ((z n i).1, (z n (i+1)).2)) ∧
      (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (C.forwardCode s a i))) ∧
      (∀ i, Tendsto (fun n => (z n (n-i)).swap) atTop (𝓝 (C.dual.forwardCode t v i))) ∧
      ∀ i, ∀ᶠ n in atTop, w n i = s i ∧ w n (n-1-i) = t i := by
  obtain ⟨z, w, hstep, hin, hout, hsym, _⟩ := finite_passages_with_ends C s t a v sm
  exact ⟨z, w, hstep, hin, hout, hsym⟩

/-- The cross equations give genuine iterates for the physical map. -/
theorem Good.realizes_segment {r : ℕ} {F : Newhouse.CrDiffeo r QuadraticBirth.Plane}
    (G : Good F) {z : ℕ → Pt} {w : Code} {n : ℕ}
    (h : ∀ i < n, (z (i+1)).1 = G.C.stable (w i) ((z i).1, (z (i+1)).2) ∧
        (z i).2 = G.C.unstable (w i) ((z i).1, (z (i+1)).2))
    (i : ℕ) (hi : i ≤ n) : (⇑F)^[i] (pt (z 0)) = pt (z i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hstep := h i hi
    have he := G.graph (w i) (z i).1 (z (i+1)).2
    rw [← hstep.2, ← hstep.1] at he
    rw [iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
    exact he

end LinkedHorseshoe.Flex
