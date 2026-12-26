import TransversalContacts

/-!
# A one-parameter family of induced angular maps

Each branch is perturbed by an explicit constant depending on its slope.
For all parameters in a proved open interval the levels of the stable
graphs move exactly by translation. The coincidence parameters for
any pair of prescribed constant tails are dense in this interval.
-/

open Set Filter Topology

noncomputable section
namespace NearCriticalHorseshoe
open TentSurvivor

/-- Radius on which all strips satisfy their error budget. -/
def motionRadius (N : ℕ) : ℝ := r N * padding N / 8

def motion (d : ℝ) (j : ℕ) := d + 2*d/r j

variable (N : ℕ) [Fact (1 ≤ N)]

theorem motionRadius_pos : 0 < motionRadius N :=
  div_pos (mul_pos (r_pos N) (padding_pos N Fact.out)) (by norm_num)

theorem motionRadius_small : motionRadius N < b N - a N := by
  have hN : 1 ≤ N := Fact.out
  have ha := a_bounds N hN
  have h₁ := mul_le_of_le_one_left ha.1.le (r_le_one N)
  have h₂ := mul_le_of_le_one_left (padding_pos N hN).le (r_le_one N)
  unfold motionRadius b
  unfold padding at h₂ ⊢
  linarith [ha.1,ha.2]

def motionDomain : Set ℝ := Ioo (-motionRadius N) (motionRadius N)

theorem motionDomain_open : IsOpen (motionDomain N) := isOpen_Ioo

theorem motionDomain_zero : (0:ℝ) ∈ motionDomain N :=
  ⟨neg_lt_zero.mpr (motionRadius_pos N),motionRadius_pos N⟩

theorem motion_small (d : motionDomain N) (j : Symbol N) :
    |motion d.val j.val| ≤ padding N / 2 := by
  have hd : |d.val| ≤ motionRadius N := (abs_lt.mpr d.property).le
  have hp := padding_pos N (Fact.out : 1 ≤ N)
  have h₁ := mul_le_of_le_one_left hp.le (r_le_one N)
  have h₂ := mul_le_mul_of_nonneg_right (r_antitone (Nat.le_of_lt_succ j.isLt)) hp.le
  unfold motionRadius at hd
  have h₃ : |2*d.val/r j.val| ≤ padding N/4 := by
    rw [abs_div,abs_mul,abs_of_pos (r_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (r_pos _)).mpr
    linarith
  exact (abs_add_le _ _).trans (by linarith)

def movingModel (d : motionDomain N) : Model N (J N) :=
  constantModel N (fun j => motion d.val j.val) (motion_small N d)

theorem motion_branch (j : ℕ) (d v : ℝ) :
    branch j (v - motion d j) - d = branch j (v - d) := by
  unfold branch motion
  field_simp [(r_pos j).ne']
  <;> ring

/-- The identity is proved on the actual fixed sequence of the branch
system. It is uniform in the stable base and the symbolic itinerary. -/
theorem moving_level (d : motionDomain N) (x : J N) (s : ℕ → Symbol N) :
    (movingModel N d).level x s = (referenceModel N).level x s + d.val := by
  let z := (movingModel N d).cross.forwardCode s x
  let w := (referenceModel N).cross.forwardCode s x
  let e (i : ℕ) := |(z i).2.val-d.val-(w i).2.val|
  have hb : BddAbove (range e) := by
    refine ⟨b N - a N + 2*padding N + |d.val|,?_⟩
    rintro _ ⟨i,rfl⟩
    change |(z i).2.val-d.val-(w i).2.val| ≤ _
    have hz := (z i).2.property
    have hw := (w i).2.property
    exact abs_le.mpr
      ⟨by linarith [hz.1,hw.2,le_abs_self d.val],
       by linarith [hz.2,hw.1,neg_le_abs d.val]⟩
  let U := sSup (range e)
  have hu (i : ℕ) : e i ≤ U := le_csSup hb ⟨i,rfl⟩
  have hstep (i : ℕ) : e i ≤ 1/2 * e (i+1) := by
    have hz : (z i).2.val =
        branch (s i).val ((z (i+1)).2.val-motion d.val (s i).val) :=
      (movingModel N d).forward_branch s x i
    have hw : (w i).2.val = branch (s i).val ((w (i+1)).2.val-0) :=
      (referenceModel N).forward_branch s x i
    rw [sub_zero] at hw
    unfold e
    rw [hz,hw,motion_branch]
    exact affine_lip _ _ _
  have hU : U ≤ 1/2 * U := by
    apply csSup_le (Set.range_nonempty e)
    rintro _ ⟨i,rfl⟩
    linarith only [hstep i,hu (i+1)]
  have he : e 0 ≤ 0 := by linarith only [hu 0,hU]
  have hv : (z 0).2.val - d.val = (w 0).2.val := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  exact sub_eq_iff_eq_add.mp hv

theorem moving_section (d : motionDomain N) (x : J N) :
    (movingModel N d).sectionSet x = (fun u => u+d.val) '' K N := by
  rw [← (referenceModel N).exact_section x (fun _ _ => rfl)]
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨s,rfl⟩,(moving_level N d x s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s,moving_level N d x s⟩

/-- Actual coincidences of the stable levels for every admissible shift. -/
theorem moving_contact (d : motionDomain N) (x y : J N) :
    ∃ s t, (referenceModel N).level x s = (movingModel N d).level y t := by
  have h : d.val ∈ (referenceModel N).contacts x y := by
    rw [(referenceModel N).contacts_exact x y (fun _ _ => rfl)]
    have hs := motionRadius_small N
    exact ⟨by linarith [d.property.1],by linarith [d.property.2]⟩
  obtain ⟨s,t,he⟩ := h
  refine ⟨s,t,?_⟩
  rw [moving_level]
  linarith

def movingTailParameters (x y : J N) (j k : Symbol N) : Set (motionDomain N) :=
  {d | ∃ s t : ℕ → Symbol N, (∀ᶠ i in atTop, s i = j) ∧ (∀ᶠ i in atTop, t i = k) ∧
    (referenceModel N).level x s = (movingModel N d).level y t}

theorem moving_tail_dense (x y : J N) (j k : Symbol N) :
    Dense (movingTailParameters N x y j k) := by
  intro d
  have h : d.val ∈ closure ((referenceModel N).tailContacts x y j k) := by
    rw [(referenceModel N).closure_tailContacts x y j k (fun _ _ => rfl)]
    have hs := motionRadius_small N
    exact ⟨by linarith [d.property.1],by linarith [d.property.2]⟩
  apply mem_closure_iff.mpr
  intro V hV hd
  have hop : IsOpen (Subtype.val '' V : Set ℝ) :=
    (motionDomain_open N).isOpenMap_subtype_val _ hV
  obtain ⟨e,⟨p,hp,he⟩,s,t,hs,ht,hst⟩ :=
    mem_closure_iff.mp h _ hop ⟨d,hd,rfl⟩
  refine ⟨p,hp,s,t,hs,ht,?_⟩
  rw [moving_level]
  linarith

end NearCriticalHorseshoe

