import GraphDifferentials
import GraphInverse

/-!
# A contracting graph transform preserving a common C¹,¹ bound

The graph over the new horizontal coordinate is the vertical part of
the image composed with the inverse horizontal map. All iterates are
uniformly bounded together with their first derivatives and the Lipschitz
constants of their derivatives. The value increments decay geometrically.
-/

noncomputable section
open Set Filter Topology Function QuadraticBirth
namespace Newhouse.Graph

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}
variable {g k u v : Plane → Y}

namespace Bounds
variable (H : Bounds F A L ε)
include H

private theorem budget : ε * (2*L)^4 + (2*ε*(2*L)) * (2*L) ≤ 1 := by
  have h : 1 ≤ L := by linarith [H.hL]
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h (by decide : 2 ≤ 4)) H.he
  linarith [H.small,mul_nonneg H.he (sq_nonneg L)]

private theorem smooth_image (hg : Admissible g) (G : CrDiffeo 1 Plane)
    (he : (⇑G) = horizontal F g)
    (hi : ∀ x z, ‖G.homeo.symm x - G.homeo.symm z‖ ≤ 2*L*‖x-z‖)
    (hd : ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ 2*L) :
    Admissible (vertical F g ∘ G.homeo.symm) := by
  have hv := H.vertical_reg hg
  have hl := H.pos
  have he' := H.he
  have hm (x z : Plane) : ‖fderiv ℝ (⇑G) x - fderiv ℝ (⇑G) z‖ ≤ 2*L*‖x-z‖ := by
    rw [he]; exact H.horizontal_lip hg x z
  have hD := inverse_lip G (by positivity) hm hi hd
  have hcomp (x : Plane) : fderiv ℝ (vertical F g ∘ G.homeo.symm) x =
      (fderiv ℝ (vertical F g) (G.homeo.symm x)).comp (fderiv ℝ (⇑G.homeo.symm) x) :=
    fderiv_comp x (hv.differentiable one_ne_zero _) (G.inverse_regular.differentiable (by simp) x)
  refine ⟨hv.comp (by simpa using G.inverse_regular),fun x =>
    (H.vertical_value hg _).trans (by linarith [H.tiny]),?_,?_⟩
  · intro x
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (H.vertical_small hg _) (hd x) (norm_nonneg _) he').trans
        (by linarith [H.tight]))
  · intro x z
    rw [hcomp,hcomp]
    have hs := (H.vertical_lip hg _ _).trans (mul_le_mul_of_nonneg_left (hi x z) (by positivity))
    refine (op_variation _ _ _ _).trans ?_
    calc
      _ ≤ ε * ((2*L)^4*‖x-z‖) + (2*ε*(2*L*‖x-z‖))*(2*L) :=
        add_le_add (mul_le_mul (H.vertical_small hg _) (hD x z) (norm_nonneg _) he')
          (mul_le_mul hs (hd z) (norm_nonneg _) (by positivity))
      _ = (ε * (2*L)^4 + (2*ε*(2*L)) * (2*L)) * ‖x-z‖ := by ring
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) H.budget

/-- The whole image of a graph is a graph in the same class. -/
theorem step (hg : Admissible g) :
    ∃ u : Plane → Y, Admissible u ∧ ∀ x, u (horizontal F g x) = (F (x,g x)).2 := by
  obtain ⟨G,he,hi,hd⟩ := H.horizontal_diffeo hg
  refine ⟨_,H.smooth_image hg G he hi hd,?_⟩
  intro x
  rw [← he,comp_apply,G.homeo.symm_apply_apply]
  rfl

private theorem cross_diff (x : Plane) :
    ‖horizontal F g x - horizontal F k x‖ ≤ ε*‖g x - k x‖ ∧
    ‖(F (x,g x)).2 - (F (x,k x)).2‖ ≤ ε*‖g x - k x‖ := by
  have h := H.err_close (x,g x) (x,k x)
  have h₀ : ‖(x,g x) - (x,k x)‖ = ‖g x-k x‖ := by
    simp [Prod.norm_def]
  rw [h₀,Prod.norm_def,max_le_iff] at h
  simpa only [horizontal,err,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right,
    sub_zero] using h

/-- C⁰ contraction. At the same input abscissa the two image points
differ by at most ε times the gap. The second image graph is nonexpansive. -/
theorem contract (hg : Admissible g) (hv : Admissible v)
    (hu : ∀ x, u (horizontal F g x) = (F (x,g x)).2)
    (hv' : ∀ x, v (horizontal F k x) = (F (x,k x)).2)
    {B : ℝ} (hb : ∀ x, ‖g x - k x‖ ≤ B) (z : Plane) :
    ‖u z - v z‖ ≤ 1/2 * B := by
  obtain ⟨G,he,_⟩ := H.horizontal_diffeo hg
  obtain ⟨x,hx⟩ := G.homeo.surjective z
  rw [he] at hx
  rw [← hx]
  obtain ⟨h₁,h₂⟩ := H.cross_diff (g := g) (k := k) x
  refine (norm_sub_le_norm_sub_add_norm_sub (u (horizontal F g x)) (v (horizontal F k x))
    (v (horizontal F g x))).trans ?_
  have h := (hv.close (horizontal F k x) (horizontal F g x)).trans
    ((norm_sub_rev _ _).le.trans h₁)
  rw [hu,hv']
  rw [hv'] at h
  have hB := (norm_nonneg _).trans (hb x)
  have h₃ := mul_le_mul_of_nonneg_left (hb x) H.he
  have h₄ := mul_le_mul_of_nonneg_right H.tiny ((norm_nonneg _).trans (hb x))
  linarith

/-- From the zero graph, the first increment is bounded by one. -/
theorem sequence :
    ∃ g : ℕ → Plane → Y, (∀ n, Admissible (g n)) ∧
      (∀ n x, ‖g (n+1) x - g n x‖ ≤ (1/2:ℝ)^n) ∧
      ∀ n x, g (n+1) (horizontal F (g n) x) = (F (x,g n x)).2 := by
  let Γ := {g : Plane → Y // Admissible g}
  have hz : Admissible (fun _ : Plane => (0 : Y)) := by
    refine ⟨contDiff_const,?_,?_,?_⟩ <;> simp
  let start : Γ := ⟨_,hz⟩
  have hnext (p : Γ) : ∃ q : Γ,
      ∀ x, q.val (horizontal F p.val x) = (F (x,p.val x)).2 := by
    obtain ⟨u,hu,he⟩ := H.step p.property
    exact ⟨⟨u,hu⟩,he⟩
  choose next hn using hnext
  let g : ℕ → Plane → Y := fun n => (next^[n] start).val
  have hg (n : ℕ) : Admissible (g n) := (next^[n] start).property
  have he (n : ℕ) (x : Plane) : g (n+1) (horizontal F (g n) x) = (F (x,g n x)).2 := by
    unfold g
    rw [iterate_succ_apply']
    exact hn _ _
  refine ⟨g,hg,?_,he⟩
  intro n
  induction n with
  | zero =>
    intro x
    change ‖g 1 x - 0‖ ≤ _
    rw [sub_zero,pow_zero]
    exact (hg 1).val x
  | succ n ih =>
    rw [pow_succ']
    exact H.contract (hg _) (hg _) (he (n+1)) (he n) ih

end Bounds
end Newhouse.Graph
