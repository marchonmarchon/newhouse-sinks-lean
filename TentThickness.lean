import TentSurvivor

/-! Thickness of the actual limiting tent survivor set of GTS (1993),
Lemma 7. The finite induced IFS is proved in TentSurvivor. The argument
below uses induction on a gap's width scale rather than assuming an
ordering of gaps across all cylinders. -/
noncomputable section
namespace TentSurvivor
open Set NewhouseGap
variable (N : ℕ) (hN : 1 ≤ N)
local notation "F" => frame N hN

abbrev G := Gap F

def baseWidth : ℝ := a N/2

include hN in
theorem base_pos : 0 < baseWidth N := by
  unfold baseWidth; linarith [(a_bounds N hN).1]

include hN in
theorem lo_mem {j : ℕ} (hj : j ≤ N) : lo N j ∈ K N := by
  rw [← (branch_ends N j).1]
  exact branch_mem N hN hj (b_mem N hN)

include hN in
theorem hi_mem {j : ℕ} (hj : j ≤ N) : hi N j ∈ K N := by
  rw [← (branch_ends N j).2]
  exact branch_mem N hN hj (a_mem N hN)

theorem branch_interval {j : ℕ} {x : ℝ} (hx : x ∈ K N) :
    branch j x ∈ Icc (lo N j) (hi N j) := by
  have h := (K_step N).mp hx |>.1
  have h₁ : c N ≤ 1-x/2 := by unfold c; linarith [h.2]
  have h₂ : 1-x/2 ≤ b N := by unfold b; linarith [h.1]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (r_pos j).le,
    mul_le_mul_of_nonneg_left h₂ (r_pos j).le⟩

include hN in
theorem cylinder_order {i j : ℕ} (hij : i < j) : hi N j < lo N i := by
  have hb : 0 ≤ b N := by linarith [(c_bounds N hN).1,(c_bounds N hN).2.1]
  have hr := r_antitone (show i+1 ≤ j by omega)
  rw [r_succ] at hr
  have h := mul_le_mul_of_nonneg_right hr hb
  have hc : b N/2 < c N := by unfold c; linarith [(c_bounds N hN).2.2]
  have h' := mul_lt_mul_of_pos_left hc (r_pos i)
  unfold hi lo
  linarith

include hN in
theorem cylinder_point {j : ℕ} (hj : j ≤ N) {x : ℝ} (hx : x ∈ K N)
    (hI : x ∈ Icc (lo N j) (hi N j)) : ∃ y ∈ K N, x = branch j y := by
  obtain ⟨i,hi',y,hy,he⟩ := branch_cover N hN hx
  have hJ := branch_interval N hy (j := i)
  rw [← he] at hJ
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · linarith [cylinder_order N hN h,hI.2,hJ.1]
    · exact h
    · linarith [cylinder_order N hN h,hI.1,hJ.2]
  exact ⟨y,hy,by simpa [hij] using he⟩

/-- A gap is either internal to one cylinder, or exactly between adjacent
first-level cylinders. This is a consequence of the IFS identity. -/
theorem classify_gap (g : G N hN) :
    (∃ j ≤ N, lo N j ≤ g.left ∧ g.right ≤ hi N j) ∨
    (∃ j < N, g.left = hi N (j+1) ∧ g.right = lo N j) := by
  obtain ⟨i,hi',x,hx,ex⟩ := branch_cover N hN g.left_mem
  obtain ⟨j,hj,y,hy,ey⟩ := branch_cover N hN g.right_mem
  have hI := branch_interval N hx (j := i)
  have hJ := branch_interval N hy (j := j)
  rw [← ex] at hI; rw [← ey] at hJ
  rcases lt_trichotomy i j with h | h | h
  · exfalso; linarith [cylinder_order N hN h,hI.1,hJ.2,g.lt]
  · subst j; exact Or.inl ⟨i,hi',hI.1,hJ.2⟩
  · right
    have ho := cylinder_order N hN h
    have el : g.left = hi N i := by
      by_contra hn
      exact g.empty _ (hi_mem N hN hi') ⟨lt_of_le_of_ne hI.2 hn,ho.trans_le hJ.1⟩
    have er : g.right = lo N j := by
      by_contra hn
      exact g.empty _ (lo_mem N hN hj) ⟨hI.2.trans_lt ho,lt_of_le_of_ne hJ.1 (Ne.symm hn)⟩
    have eij : i = j+1 := by
      by_contra hn
      have hlt : j+1 < i := by omega
      have hmid := cylinder_order N hN hlt
      have hmid' := cylinder_order N hN (show j < j+1 by omega)
      have hlen : lo N (j+1) ≤ hi N (j+1) := by
        unfold lo hi
        exact mul_le_mul_of_nonneg_left (c_bounds N hN).2.1.le (r_pos _).le
      exact g.empty _ (lo_mem N hN (show j+1 ≤ N by omega))
        ⟨by linarith,by linarith⟩
    exact ⟨j,by omega,by simpa [eij] using el,er⟩

def scale (j : ℕ) : ℝ := r j/2

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; linarith [r_pos j]
theorem scale_le_half (j : ℕ) : scale j ≤ 1/2 := by unfold scale; linarith [r_le_one j]

def inv (j : ℕ) (x : ℝ) : ℝ := 2*(1-x/r j)

theorem inv_branch (j : ℕ) (x : ℝ) : inv j (branch j x) = x := by
  unfold inv branch; field_simp [(r_pos j).ne'] <;> ring

theorem branch_inv (j : ℕ) (x : ℝ) : branch j (inv j x) = x := by
  unfold inv branch; field_simp [(r_pos j).ne'] <;> ring

theorem branch_diff (j : ℕ) (x y : ℝ) :
    branch j x - branch j y = scale j*(y-x) := by unfold branch scale; ring

include hN in
theorem inv_mem {j : ℕ} (hj : j ≤ N) {x : ℝ} (hx : x ∈ K N)
    (hI : x ∈ Icc (lo N j) (hi N j)) : inv j x ∈ K N := by
  obtain ⟨y,hy,rfl⟩ := cylinder_point N hN hj hx hI
  rwa [inv_branch]

/-- Reverse the orientation and expand a gap inside a cylinder. -/
noncomputable def pull (g : G N hN) (j : ℕ) (hj : j ≤ N)
    (hl : lo N j ≤ g.left) (hr : g.right ≤ hi N j) : G N hN where
  left := inv j g.right
  right := inv j g.left
  lt := by
    have h := branch_diff j (inv j g.left) (inv j g.right)
    rw [branch_inv,branch_inv] at h
    by_contra! hn
    have hh := mul_nonneg (scale_pos j).le (sub_nonneg.mpr hn)
    linarith [g.lt]
  left_mem := inv_mem N hN hj g.right_mem ⟨hl.trans g.lt.le,hr⟩
  right_mem := inv_mem N hN hj g.left_mem ⟨hl,g.lt.le.trans hr⟩
  empty := by
    intro x hx h
    have hm := branch_mem N hN hj hx
    have h₁ := branch_diff j x (inv j g.left)
    have h₂ := branch_diff j (inv j g.right) x
    rw [branch_inv] at h₁ h₂
    have hp := mul_pos (scale_pos j) (sub_pos.mpr h.2)
    have hq := mul_pos (scale_pos j) (sub_pos.mpr h.1)
    exact g.empty _ hm ⟨by linarith,by linarith⟩

theorem pull_width (g : G N hN) (j : ℕ) (hj : j ≤ N)
    (hl : lo N j ≤ g.left) (hr : g.right ≤ hi N j) :
    g.width = scale j*(pull N hN g j hj hl hr).width := by
  have he := branch_diff j (inv j g.right) (inv j g.left)
  rw [branch_inv,branch_inv] at he
  exact he

theorem top_width (g : G N hN) (j : ℕ)
    (hl : g.left = hi N (j+1)) (hr : g.right = lo N j) :
    g.width = r j*baseWidth N := by
  unfold Gap.width; rw [hl,hr]; unfold lo hi baseWidth c b
  rw [r_succ]; ring

theorem cylinder_width (j : ℕ) : hi N j-lo N j = r j*(b N-c N) := by
  unfold hi lo; ring

theorem hull_bound (g : G N hN) : g.width < 1 := by
  have hl := (frame N hN).bounded g.left_mem
  have hr := (frame N hN).bounded g.right_mem
  change a N ≤ g.left ∧ g.left ≤ b N at hl
  change a N ≤ g.right ∧ g.right ≤ b N at hr
  unfold Gap.width
  linarith [(a_bounds N hN).1,(c_bounds N hN).2.2,hl.1,hr.2]

theorem nat_le_two_pow (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast; rw [pow_succ]
    have h : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    linarith

theorem scale_depth (w : ℝ) (hw : 0 < w) : ∃ n : ℕ, 1 < w*(2:ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/w)
  refine ⟨n,?_⟩
  have hh := mul_lt_mul_of_pos_left (hn.trans_le (nat_le_two_pow n)) hw
  have he : w*(1/w) = 1 := by field_simp [hw.ne']
  linarith

theorem pull_grows (g : G N hN) (j : ℕ) (hj : j ≤ N)
    (hl : lo N j ≤ g.left) (hr : g.right ≤ hi N j) :
    2*g.width ≤ (pull N hN g j hj hl hr).width := by
  have he := pull_width N hN g j hj hl hr
  have hh := mul_le_mul_of_nonneg_right (scale_le_half j)
    (pull N hN g j hj hl hr).width_pos.le
  linarith

/-- All gaps are no wider than the largest first-level gap. -/
theorem gap_bound_aux (n : ℕ) (g : G N hN) (hn : 1 < g.width*(2:ℝ)^n) :
    g.width ≤ baseWidth N := by
  induction n generalizing g with
  | zero => exfalso; simp at hn; linarith [hull_bound N hN g]
  | succ n ih =>
    rcases classify_gap N hN g with ⟨j,hj,hl,hr⟩ | ⟨j,hj,hl,hr⟩
    · let q := pull N hN g j hj hl hr
      have hg : 2*g.width ≤ q.width := pull_grows N hN g j hj hl hr
      have hp := mul_le_mul_of_nonneg_right hg (show 0 ≤ (2:ℝ)^n by positivity)
      rw [pow_succ] at hn
      have hq : 1 < q.width*(2:ℝ)^n := by nlinarith
      have hh := ih q hq
      linarith [g.width_pos]
    · rw [top_width N hN g j hl hr]
      exact mul_le_of_le_one_left (base_pos N hN).le (r_le_one j)

theorem gap_bound (g : G N hN) : g.width ≤ baseWidth N := by
  obtain ⟨n,hn⟩ := scale_depth g.width g.width_pos
  exact gap_bound_aux N hN n g hn

theorem internal_small (g : G N hN) (i : ℕ) (hi' : i ≤ N)
    (hl : lo N i ≤ g.left) (hr : g.right ≤ hi N i) :
    g.width ≤ scale i*baseWidth N := by
  rw [pull_width N hN g i hi' hl hr]
  exact mul_le_mul_of_nonneg_left (gap_bound N hN _) (scale_pos i).le

/-- Any gap with an endpoint strictly inside a cylinder cannot extend
past its other boundary, because both boundary points survive. -/
theorem left_endpoint_guard (g : G N hN) (i : ℕ) (hi' : i ≤ N)
    (hl : lo N i < g.right) : lo N i ≤ g.left := by
  by_contra! hn
  exact g.empty _ (lo_mem N hN hi') ⟨hn,hl⟩

theorem right_endpoint_guard (g : G N hN) (i : ℕ) (hi' : i ≤ N)
    (hr : g.left < hi N i) : g.right ≤ hi N i := by
  by_contra! hn
  exact g.empty _ (hi_mem N hN hi') ⟨hr,hn⟩

/-- Width and bridge estimates of Lemma 7 for a single base gap.
They are strict for every gap inside its adjacent cylinder. -/
theorem top_bridges (g : G N hN) (j : ℕ) (hj : j < N)
    (hl : g.left = hi N (j+1)) (hr : g.right = lo N j) :
    tau N*g.width ≤ g.left-lo N (j+1) ∧
    tau N*g.width ≤ hi N j-g.right := by
  rw [top_width N hN g j hl hr,hl,hr,cylinder_width,cylinder_width]
  have h := tau_identity N hN
  have he := congrArg (fun t : ℝ => r j*t) h
  have hb := base_pos N hN
  have hp : 0 ≤ tau N := by unfold tau; linarith [pow_ge_two N hN]
  rw [r_succ]
  unfold baseWidth
  constructor <;> nlinarith [he, mul_nonneg (r_pos j).le (mul_nonneg hp (a_bounds N hN).1.le)]

/-- A per-gap version of the two boundary and two comparison conditions. -/
def Good (g : G N hN) : Prop :=
  tau N*g.width ≤ g.left-a N ∧ tau N*g.width ≤ b N-g.right ∧
  ∀ q : G N hN, g.width ≤ q.width →
    (g.right ≤ q.left → tau N*g.width ≤ q.left-g.right) ∧
    (q.right ≤ g.left → tau N*g.width ≤ g.left-q.right)

theorem good_top (g : G N hN) (j : ℕ) (hj : j < N)
    (hl : g.left = hi N (j+1)) (hr : g.right = lo N j) : Good N hN g := by
  obtain ⟨hL,hR⟩ := top_bridges N hN g j hj hl hr
  have hlo := (K_step N).mp (lo_mem N hN (show j+1 ≤ N by omega)) |>.1.1
  have hhi := (K_step N).mp (hi_mem N hN (show j ≤ N by omega)) |>.1.2
  refine ⟨by linarith,by linarith,?_⟩
  intro q hq
  constructor
  · intro ho
    have havoid : hi N j ≤ q.left := by
      by_contra! hh
      have hqr := right_endpoint_guard N hN q j (by omega) hh
      have hql : lo N j ≤ q.left := by linarith
      have hs := internal_small N hN q j (by omega) hql hqr
      have hw := top_width N hN g j hl hr
      unfold scale at hs
      have hp := mul_pos (r_pos j) (base_pos N hN)
      nlinarith
    linarith
  · intro ho
    have havoid : q.right ≤ lo N (j+1) := by
      by_contra! hh
      have hql := left_endpoint_guard N hN q (j+1) (by omega) hh
      have hqr : q.right ≤ hi N (j+1) := by linarith
      have hs := internal_small N hN q (j+1) (by omega) hql hqr
      have hw := top_width N hN g j hl hr
      unfold scale at hs; rw [r_succ] at hs
      have hp := mul_pos (r_pos j) (base_pos N hN)
      nlinarith
    linarith

/-- Goodness descends from the expanded gap to its image. Gaps outside
the cylinder are handled by the boundary estimates; overlapping gaps
are pulled back to the same copy of K. -/
theorem good_internal (g : G N hN) (j : ℕ) (hj : j ≤ N)
    (hl : lo N j ≤ g.left) (hr : g.right ≤ hi N j)
    (hgood : Good N hN (pull N hN g j hj hl hr)) : Good N hN g := by
  let p := pull N hN g j hj hl hr
  have hgood' : Good N hN p := hgood
  obtain ⟨hL,hR,hcompare⟩ := hgood'
  have hw : g.width = scale j*p.width := pull_width N hN g j hj hl hr
  have heL : g.left-lo N j = scale j*(b N-p.right) := by
    have h := branch_diff j (inv j g.left) (b N)
    rw [branch_inv,(branch_ends N j).1] at h
    exact h
  have heR : hi N j-g.right = scale j*(p.left-a N) := by
    have h := branch_diff j (a N) (inv j g.right)
    rw [branch_inv,(branch_ends N j).2] at h
    exact h
  have hLm := mul_le_mul_of_nonneg_left hR (scale_pos j).le
  have hRm := mul_le_mul_of_nonneg_left hL (scale_pos j).le
  have hmL : tau N*g.width ≤ g.left-lo N j := by rw [hw,heL]; nlinarith
  have hmR : tau N*g.width ≤ hi N j-g.right := by rw [hw,heR]; nlinarith
  have hlo := (K_step N).mp (lo_mem N hN hj) |>.1.1
  have hhi := (K_step N).mp (hi_mem N hN hj) |>.1.2
  refine ⟨by linarith,by linarith,?_⟩
  intro q hq
  constructor
  · intro ho
    by_cases houtside : hi N j ≤ q.left
    · linarith
    have hql : lo N j ≤ q.left := by linarith [g.lt]
    have hqr := right_endpoint_guard N hN q j hj (lt_of_not_ge houtside)
    let q' := pull N hN q j hj hql hqr
    have hqw : q.width = scale j*q'.width := pull_width N hN q j hj hql hqr
    have hpq : p.width ≤ q'.width := by
      apply (mul_le_mul_iff_right₀ (scale_pos j)).mp
      linarith
    have he : q.left-g.right = scale j*(p.left-q'.right) := by
      have h := branch_diff j (inv j q.left) (inv j g.right)
      rwa [branch_inv,branch_inv] at h
    have horder : q'.right ≤ p.left := by
      by_contra! hn
      have hh := mul_neg_of_pos_of_neg (scale_pos j) (sub_neg.mpr hn)
      linarith
    have hh := mul_le_mul_of_nonneg_left ((hcompare q' hpq).2 horder) (scale_pos j).le
    rw [hw,he]; nlinarith
  · intro ho
    by_cases houtside : q.right ≤ lo N j
    · linarith
    have hql := left_endpoint_guard N hN q j hj (lt_of_not_ge houtside)
    have hqr : q.right ≤ hi N j := by linarith [g.lt]
    let q' := pull N hN q j hj hql hqr
    have hqw : q.width = scale j*q'.width := pull_width N hN q j hj hql hqr
    have hpq : p.width ≤ q'.width := by
      apply (mul_le_mul_iff_right₀ (scale_pos j)).mp
      linarith
    have he : g.left-q.right = scale j*(q'.left-p.right) := by
      have h := branch_diff j (inv j g.left) (inv j q.right)
      rwa [branch_inv,branch_inv] at h
    have horder : p.right ≤ q'.left := by
      by_contra! hn
      have hh := mul_neg_of_pos_of_neg (scale_pos j) (sub_neg.mpr hn)
      linarith
    have hh := mul_le_mul_of_nonneg_left ((hcompare q' hpq).1 horder) (scale_pos j).le
    rw [hw,he]; nlinarith

theorem good_aux (n : ℕ) (g : G N hN) (hn : 1 < g.width*(2:ℝ)^n) : Good N hN g := by
  induction n generalizing g with
  | zero => exfalso; simp at hn; linarith [hull_bound N hN g]
  | succ n ih =>
    rcases classify_gap N hN g with ⟨j,hj,hl,hr⟩ | ⟨j,hj,hl,hr⟩
    · apply good_internal N hN g j hj hl hr
      apply ih
      have hh := mul_le_mul_of_nonneg_right (pull_grows N hN g j hj hl hr)
        (show 0 ≤ (2:ℝ)^n by positivity)
      rw [pow_succ] at hn
      nlinarith
    · exact good_top N hN g j hj hl hr

/-- The actual limiting survivor set has thickness at least 2^N-1.
This is the lower bound needed in the classical Newhouse proof. -/
theorem tent_thickness : Thick F (tau N) := by
  have hg : ∀ g : G N hN, Good N hN g := by
    intro g
    obtain ⟨n,hn⟩ := scale_depth g.width g.width_pos
    exact good_aux N hN n g hn
  exact ⟨fun g => ⟨(hg g).1,(hg g).2.1⟩,fun g q h => (hg g).2.2 q h⟩

/-- The complementary gap immediately above the leftmost cylinder.
Its left bridge reaches the hull boundary, giving the matching upper
bound on thickness. -/
noncomputable def leftmostGap : G N hN where
  left := hi N N
  right := lo N (N-1)
  lt := cylinder_order N hN (by omega)
  left_mem := hi_mem N hN le_rfl
  right_mem := lo_mem N hN (by omega)
  empty := by
    intro x hx hxg
    obtain ⟨j,hj,y,hy,he⟩ := branch_cover N hN hx
    have hI := branch_interval N hy (j := j)
    rw [← he] at hI
    by_cases heq : j = N
    · subst j; linarith [hI.2,hxg.1]
    · have hle : j ≤ N-1 := by omega
      by_cases hEq : j = N-1
      · rw [hEq] at hI; linarith [hI.1,hxg.2]
      · have hh := cylinder_order N hN (show j < N-1 by omega)
        have hlen : lo N (N-1) ≤ hi N (N-1) := by
          unfold lo hi
          exact mul_le_mul_of_nonneg_left (c_bounds N hN).2.1.le (r_pos _).le
        linarith [hI.1,hxg.2]

theorem leftmost_bridge_exact :
    (leftmostGap N hN).left-a N = tau N*(leftmostGap N hN).width := by
  let j := N-1
  have hj : j+1 = N := by dsimp [j]; omega
  have hw : (leftmostGap N hN).width = r j*baseWidth N := by
    apply top_width N hN _ j
    · change hi N N = hi N (j+1); rw [hj]
    · rfl
  have ha : a N = lo N N := a_eq N hN
  rw [hw,ha]
  change hi N N-lo N N = tau N*(r j*baseWidth N)
  rw [cylinder_width,← tau_identity N hN]
  have hscale : r N = r j/2 := by rw [← hj,r_succ]
  rw [hscale]
  unfold baseWidth
  ring

/-- The lower bound is sharp, in the gap-distance formulation of
thickness used by NewhouseGap. -/
theorem tent_thickness_optimal (T : ℝ) (h : Thick F T) : T ≤ tau N := by
  let g := leftmostGap N hN
  have hh := (h.1 g).1
  change T*g.width ≤ g.left-a N at hh
  have he : g.left-a N = tau N*g.width := leftmost_bridge_exact N hN
  rw [he] at hh
  exact le_of_mul_le_mul_right hh g.width_pos

theorem exact_tent_thickness (T : ℝ) : Thick F T ↔ T ≤ tau N := by
  constructor
  · exact tent_thickness_optimal N hN T
  · intro hT
    have h := tent_thickness N hN
    constructor
    · intro g
      have hh := mul_le_mul_of_nonneg_right hT g.width_pos.le
      exact ⟨hh.trans (h.1 g).1,hh.trans (h.1 g).2⟩
    · intro g q hq
      have hh := mul_le_mul_of_nonneg_right hT g.width_pos.le
      exact ⟨fun ho => hh.trans ((h.2 g q hq).1 ho),fun ho => hh.trans ((h.2 g q hq).2 ho)⟩

end TentSurvivor
