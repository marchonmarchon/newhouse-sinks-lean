import FlexJets
import FlexField

/-!
# Continuation of the two horizontal strips

For any prescribed input abscissa and output ordinate in the padded
interval, solve the second coordinate by the intermediate value theorem.
A first derivative bound controls the two mixed coordinates jointly.
All estimates use physical coordinates in a closed slab.
-/

noncomputable section
open Set Filter Topology Function Newhouse QuadraticBirth CrossHorseshoe
namespace LinkedHorseshoe.Flex

variable {r : ℕ} {F : CrDiffeo r Plane}

theorem slab_convex (b : Bool) : Convex ℝ (slab b) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem in_slab (b : Bool) (x y : I) {t : ℝ}
    (h : |t - (foot b+2/5*y.val)| ≤ 1/100000) : (x.val,t) ∈ slab b := by
  obtain ⟨h₀,h₁⟩ := y.property
  obtain ⟨ha,hb⟩ := abs_le.mp h
  exact ⟨x.property,by dsimp; constructor <;> linarith⟩

theorem Good.src_mem (G : Good F) (b : Bool) (p : Pt) : src G.C b p ∈ slab b :=
  in_slab b p.1 p.2 (G.right b p.1 p.2)

private theorem in_pad (b : Bool) (x y : I) {s t : ℝ}
    (hs : |s - (side b+1/3*x.val)| ≤ 1/100000)
    (ht : |t - (foot b+2/5*y.val)| ≤ 1/100000) : s ∈ P ∧ t ∈ P := by
  obtain ⟨hx₀,hx₁⟩ := x.property
  obtain ⟨hy₀,hy₁⟩ := y.property
  obtain ⟨ha,hb⟩ := abs_le.mp hs
  obtain ⟨hc,hd⟩ := abs_le.mp ht
  cases b <;> simp only [side,foot,if_true,Bool.false_eq_true,if_false] at ha hb hc hd <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The inverse ordinate lies within the claimed tolerance of the
affine inverse, and the output abscissa stays in the padded interval. -/
theorem solve (H : JetBounds F (1/100000)) (b : Bool) (p : Pt) :
    ∃ w : Pt, F (p.1.val,w.2.val) = (w.1.val,p.2.val) ∧
      |w.1.val - (side b + 1/3*p.1.val)| ≤ 1/100000 ∧
      |w.2.val - (foot b + 2/5*p.2.val)| ≤ 1/100000 := by
  obtain ⟨x,y⟩ := p
  let m := foot b + 2/5*y.val
  let l := m - 1/100000
  let u := m + 1/100000
  let g := fun t : ℝ => (F (x.val,t)).2
  have hm (t : ℝ) (h : t ∈ Icc l u) : |t - m| ≤ 1/100000 := by
    obtain ⟨hl,hu⟩ := h
    unfold l at hl
    unfold u at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hv (t : ℝ) (h : t ∈ Icc l u) : |g t - 5/2*(t-foot b)| ≤ 1/100000 := by
    have he := H.value b _ (in_slab b x y (hm t h))
    rw [Prod.norm_def,max_lt_iff] at he
    exact (Real.norm_eq_abs _ ▸ he.2.le)
  have hle : l ≤ u := by unfold l u; linarith
  have hc : Continuous g := (F.homeo.continuous.comp
    (continuous_const.prodMk continuous_id)).snd
  have hleft : g l ≤ y.val := by
    have h := (abs_le.mp (hv l ⟨le_rfl,hle⟩)).2
    unfold l m at h ⊢
    linarith
  have hright : y.val ≤ g u := by
    have h := (abs_le.mp (hv u ⟨hle,le_rfl⟩)).1
    unfold u m at h ⊢
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hle hc.continuousOn
    (show y.val ∈ Icc (g l) (g u) from ⟨hleft,hright⟩)
  let s := (F (x.val,t)).1
  have hs : |s - (side b+1/3*x.val)| ≤ 1/100000 := by
    have hh := H.value b _ (in_slab b x y (hm t ht))
    rw [Prod.norm_def,max_lt_iff] at hh
    rw [← Real.norm_eq_abs]
    exact hh.1.le
  obtain ⟨hsp,htp⟩ := in_pad b x y hs (hm t ht)
  exact ⟨(⟨s,hsp⟩,⟨t,htp⟩),Prod.ext rfl he,hs,hm t ht⟩

theorem affine_error (hr : 1 ≤ r) (b : Bool) {z w : Plane}
    (hL : ∀ p ∈ slab b, ‖fderiv ℝ (⇑F) p - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000)
    (hz : z ∈ slab b) (hw : w ∈ slab b) :
    ‖(F z - F w) - QuadraticBirth.diagonal (1/3) (5/2) (z-w)‖ ≤
      1/100000 * ‖z-w‖ := by
  let L := QuadraticBirth.diagonal (1/3) (5/2)
  let g := fun p => F p - L p
  have hg (p : Plane) : HasFDerivAt g (fderiv ℝ (⇑F) p - L) p :=
    ((F.regular.differentiable (by simpa using Nat.ne_of_gt hr) p).hasFDerivAt).sub L.hasFDerivAt
  have h := (slab_convex b).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hg p).differentiableAt) (fun p hp =>
      (hg p).fderiv.symm ▸ hL p hp) hw hz
  unfold g at h
  rw [sub_sub_sub_comm,←map_sub L] at h
  exact h

private theorem solve_estimate {x y s t : ℝ}
    (h : ‖((s,y) : Plane) - QuadraticBirth.diagonal (1/3) (5/2) (x,t)‖ ≤
       1/100000 * ‖((x,t) : Plane)‖) :
    |s| ≤ 1/2 * max |x| |y| ∧ |t| ≤ 1/2 * max |x| |y| := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff] at h
  change ‖s - 1/3*x‖ ≤ 1/100000 * max ‖x‖ ‖t‖ ∧
    ‖y - 5/2*t‖ ≤ 1/100000 * max ‖x‖ ‖t‖ at h
  simp only [Real.norm_eq_abs] at h
  have hM : max |x| |t| ≤ max |x| |y| + |t| :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (le_add_of_nonneg_left ((abs_nonneg _).trans (le_max_left _ _)))
  have hY := le_max_right |x| |y|
  have hX := le_max_left |x| |y|
  have hT : |t| ≤ 1/2 * max |x| |y| := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp h.2
    have h₂ := abs_le.mp hY
    apply abs_le.mpr
    constructor <;> rcases le_total 0 t with ht|ht
    all_goals first | rw [abs_of_nonneg ht] at hM h₀ h₁ | rw [abs_of_nonpos ht] at hM h₀ h₁
    all_goals linarith [abs_nonneg y]
  refine ⟨abs_le.mpr ?_,hT⟩
  obtain ⟨h₀,h₁⟩ := abs_le.mp h.1
  have h₂ := abs_le.mp hX
  constructor <;> linarith [abs_nonneg x]

private theorem compare (hr : 1 ≤ r) (H : JetBounds F (1/100000)) (b : Bool)
    (p q u v : Pt)
    (hu : F (p.1.val,u.2.val) = (u.1.val,p.2.val))
    (hv : F (q.1.val,v.2.val) = (v.1.val,q.2.val))
    (h₁ : |u.2.val - (foot b + 2/5*p.2.val)| ≤ 1/100000)
    (h₂ : |v.2.val - (foot b + 2/5*q.2.val)| ≤ 1/100000) :
    dist u.1 v.1 ≤ 1/2 * dist p q ∧ dist u.2 v.2 ≤ 1/2 * dist p q := by
  have he := affine_error (F := F) hr b (fun z hz => (H.first b z hz).le)
    (in_slab b p.1 p.2 h₁) (in_slab b q.1 q.2 h₂)
  rw [hu,hv] at he
  rw [Prod.dist_eq]
  change dist u.1.val v.1.val ≤ 1/2 * max (dist p.1.val q.1.val) (dist p.2.val q.2.val) ∧
    dist u.2.val v.2.val ≤ 1/2 * max (dist p.1.val q.1.val) (dist p.2.val q.2.val)
  simp only [Real.dist_eq]
  exact solve_estimate he

private theorem pad_diameter (x y : I) : dist x y ≤ 2 := by
  obtain ⟨ha,hb⟩ := x.property
  obtain ⟨hc,hd⟩ := y.property
  change dist x.val y.val ≤ 2
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Uniform estimates on physical rectangles yield a genuine contracting
cross form with the graph identity for the original map. -/
theorem of_jets (hr : 1 ≤ r) (H : JetBounds F (1/100000)) :
    Nonempty (Good F) := by
  choose w hw using solve H
  have h (b : Bool) (p q : Pt) := compare hr H b p q (w b p) (w b q)
    (hw b p).1 (hw b q).1 (hw b p).2.2 (hw b q).2.2
  let C : System := {
    stable := fun b p => (w b p).1
    unstable := fun b p => (w b p).2
    k := ⟨1/2,by norm_num⟩
    strict := by change (1/(2:ℝ)) < 1; norm_num
    stableLip := fun b => LipschitzWith.of_dist_le_mul (fun p q => (h b p q).1)
    unstableLip := fun b => LipschitzWith.of_dist_le_mul (fun p q => (h b p q).2)
    D := 2
    D_nonneg := by norm_num
    bounded := fun p q => by rw [Prod.dist_eq]; exact max_le (pad_diameter _ _) (pad_diameter _ _)
  }
  exact ⟨⟨C,le_rfl,fun b x y => (hw b (x,y)).2.1,fun b x y => (hw b (x,y)).2.2,
    fun b x y => (hw b (x,y)).1,fun b z hz => (H.first b z hz).le,
    H.second,fun z hz => (H.gate0 z hz).le,
    fun z hz => (H.gate1 z hz).le⟩⟩

/-- The full ambient compact-open neighborhood, without fixing any strip. -/
theorem eventually_good (hr : 2 ≤ r) :
    ∀ᶠ F in 𝓝 (base r), Nonempty (Good F) := by
  filter_upwards [eventually_jets hr (by norm_num : (0:ℝ) < 1/100000)] with F H
  exact of_jets (by omega) H

end LinkedHorseshoe.Flex
