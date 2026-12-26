import FlexCone
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

structure Path where
  A : ℕ → Op
  ok : ∀ i, near (A i)

namespace Path
variable (R : Path)
def dir : ℕ → ℝ
  | 0 => 0
  | n+1 => slope (R.A n) (dir n)

def scale : ℕ → ℝ
  | 0 => 1
  | n+1 => scale n * vert (R.A n) (R.dir n)

theorem tiny (i : ℕ) : |R.dir i| ≤ 1/5000 := by
  induction i with
  | zero => norm_num [dir]
  | succ n ih => exact slope_small (R.ok n) ih

theorem unit (i : ℕ) : |R.dir i| ≤ 1 := by linarith [R.tiny i]

theorem growth (n : ℕ) : 2^n ≤ R.scale n ∧ R.scale n ≤ (301/100)^n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := vert_bound (R.ok n) (R.unit n)
    rw [scale,pow_succ,pow_succ]
    exact ⟨mul_le_mul ih.1 hl (by norm_num) (by linarith [show (0:ℝ) ≤ 2^n by positivity]),
      mul_le_mul ih.2 hu (by linarith) (by positivity)⟩

theorem pos (n : ℕ) : 0 < R.scale n :=
  lt_of_lt_of_le (by positivity) (R.growth n).1

def vec (i : ℕ) := R.scale i • axis (R.dir i)
theorem next (i : ℕ) : R.A i (R.vec i) = R.vec (i+1) := by
  unfold vec
  rw [dir,scale,map_smul,mul_smul]
  congr 1
  apply Prod.ext
  · exact (by rw [mul_comm]; exact (slope_mul (R.ok i) (R.unit i)).symm :
       (R.A i (axis (R.dir i))).1 = vert (R.A i) (R.dir i) * slope (R.A i) (R.dir i))
  · change vert _ _ = _ * (1:ℝ)
    rw [mul_one]

theorem track {z : ℕ → Plane} {n : ℕ}
    (hs : ∀ i < n, z (i+1) = R.A i (z i)) (hz : (z 0).1 = 0) :
    z n = (z 0).2 • R.vec n := by
  induction n with
  | zero =>
    apply Prod.ext <;> simp [vec,axis,scale,dir,hz]
  | succ i ih =>
    rw [hs i (by omega),ih (fun j hj => hs j (by omega)), map_smul, R.next]

private lemma debit {a b e f h k u v : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f) (hh : e ≤ h) (hk : h ≤ k)
    (hs : f ≤ 1/5000*(k-h)+1/2*e) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hd : |a-b| ≤ 1/5000*(k-h)+1/5000*e)
    (hu : 0 < u) (hv : 0 < v) (hi : (1-(h-e)/1000)*u ≤ v) :
    f ≤ k ∧ (1-(k-f)/1000)*(u*a) ≤ v*b := by
  have herr : 1/5000*(k-h)+1/5000*e ≤ 2*((k-f)/1000-(h-e)/1000) := by linarith
  refine ⟨by linarith,?_⟩
  by_cases hbig : 1 ≤ (h-e)/1000
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hu.le (by linarith))).trans
      (mul_nonneg hv.le (by linarith))
  have hh' : (1-(k-f)/1000)*a ≤ (1-(h-e)/1000)*b := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd.trans herr))
      (show 0 ≤ 1-(h-e)/1000 by linarith)
    have h2 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (k-f)/1000-(h-e)/1000 by linarith)
    have h3 := mul_nonneg (show 0 ≤ (h-e)/1000 by linarith)
      (show 0 ≤ (k-f)/1000-(h-e)/1000 by linarith)
    linarith
  calc
    _ = (1-(k-f)/1000)*a*u := by ring
    _ ≤ (1-(h-e)/1000)*b*u := mul_le_mul_of_nonneg_right hh' hu.le
    _ = (1-(h-e)/1000)*u*b := by ring
    _ ≤ v*b := mul_le_mul_of_nonneg_right hi (by linarith)

theorem compare (S : Path) (H : ℕ → ℝ) {n : ℕ} (h0 : H 0 = 0)
    (h : ∀ i < n, ‖R.A i-S.A i‖ ≤ 1/5000*(H (i+1)-H i)) :
    (1-H n/1000)*R.scale n ≤ S.scale n := by
  suffices |R.dir n-S.dir n| ≤ H n ∧
      (1-(H n-|R.dir n-S.dir n|)/1000)*R.scale n ≤ S.scale n from
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (R.dir n-S.dir n)])
      (R.pos n).le).trans this.2
  induction n with
  | zero => simp [scale,dir,h0]
  | succ i ih =>
    have hh := h i (by omega)
    have hi := ih (fun j hj => h j (by omega))
    have ha := (vert_bound (R.ok i) (R.unit i)).1
    have hb := (vert_bound (S.ok i) (S.unit i)).1
    have he := split_step (R.ok i) (S.ok i) (R.tiny i) (S.tiny i) hh
    exact debit (abs_nonneg _) (abs_nonneg _) hi.1 (by linarith [norm_nonneg (R.A i-S.A i)])
      he.2 ha hb he.1 (R.pos i) (S.pos i) hi.2
end Path

end LinkedHorseshoe.Flex
