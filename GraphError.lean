import FlexCross
import GraphData
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Newhouse.Graph Metric
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}
    {g : Plane → Y} {G : CrDiffeo 1 Plane}

/-- The graph itself can be curved. Its contribution to the second
difference of the induced map is multiplied by the small normal coupling. -/
theorem graph_error (H : Bounds F A L ε) (hg : Admissible g)
    (he : ∀ x, F (x,g x) = (G x,g (G x))) :
    (∀ x, ‖G x - A x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ (⇑G) x - fderiv ℝ (⇑A) x‖ ≤ ε) ∧
    ∀ x y, ‖(fderiv ℝ (⇑G) x - fderiv ℝ (⇑A) x) -
      (fderiv ℝ (⇑G) y - fderiv ℝ (⇑A) y)‖ ≤ 2*ε*‖x-y‖ := by
  let X := fun x => (x,g x)
  let B := fun x => (ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ g x)
  let D := fderiv ℝ (err F A)
  have gd := hg.reg.differentiable one_ne_zero
  have fd := F.regular.differentiable (by simpa using (show r ≠ 0 from Nat.ne_of_gt H.hr))
  have ad := A.regular.differentiable (by norm_num)
  have hd : Differentiable ℝ (err F A) :=
    fd.sub ((ad.comp differentiable_fst).prodMk (differentiable_const _))
  have hb (x v : Plane) : ‖B x v‖ ≤ ‖v‖ :=
    norm_prod_le_iff.mpr ⟨le_rfl,by simpa using
      (fderiv ℝ g x).le_of_opNorm_le_of_le (hg.der x) (le_refl ‖v‖)⟩
  have hder (x v : Plane) :
      (fderiv ℝ (⇑G) x - fderiv ℝ (⇑A) x) v = (D (X x) (B x v)).1 := by
    have h1 : HasFDerivAt X (B x) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (gd x).hasFDerivAt
    have h2 := ((hd (X x)).hasFDerivAt.comp x h1).fst
    have h3 : (fun t => ((err F A ∘ X) t).1) = (⇑G) - (⇑A) := by
      funext t
      simp [err,X,he]
    have h4 := ((G.regular.differentiable one_ne_zero x).hasFDerivAt.sub (ad x).hasFDerivAt)
    rw [← h3] at h4
    exact DFunLike.congr_fun (h4.unique h2) v
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_⟩
  · have h := (norm_fst_le _).trans (H.val (x,g x) (hg.val x))
    simpa [err,he] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ H.he
    intro v
    rw [hder]
    exact (norm_fst_le _).trans ((D (X x)).le_of_opNorm_le_of_le (H.der _) (hb x v))
  · have hxy : ‖X x-X y‖ ≤ ‖x-y‖ := by
      have hh := (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => gd z) (fun z _ => hg.der z) (mem_univ y) (mem_univ x)
      exact norm_prod_le_iff.mpr ⟨le_rfl,by simpa using hh⟩
    have he0 := H.he
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hB : ‖B x v - B y v‖ ≤ ‖x-y‖*‖v‖ := by
      apply norm_prod_le_iff.mpr
      refine ⟨?_, (fderiv ℝ g x - fderiv ℝ g y).le_of_opNorm_le_of_le (hg.lip x y) le_rfl⟩
      change ‖v-v‖ ≤ _
      simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    rw [ContinuousLinearMap.sub_apply,hder,hder]
    apply (norm_fst_le (D (X x) (B x v) - D (X y) (B y v))).trans
    rw [← sub_add_sub_cancel _ (D (X y) (B x v))]
    refine (norm_add_le _ _).trans ?_
    have ha := (D (X x) - D (X y)).le_of_opNorm_le_of_le
      ((H.lip _ _).trans (mul_le_mul_of_nonneg_left hxy he0)) (hb x v)
    rw [ContinuousLinearMap.sub_apply] at ha
    rw [← map_sub (D (X y))]
    exact (add_le_add ha ((D (X y)).le_of_opNorm_le_of_le (H.der _) hB)).trans (by apply le_of_eq; ring)

end LinkedHorseshoe.Flex
