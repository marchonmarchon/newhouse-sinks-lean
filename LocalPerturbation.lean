import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel

/-!
# Local affine perturbations

At a fixed landing, multiply an affine correction by a smooth bump. Evaluation
at the affine parameter factors through a fixed smooth compactly supported
vector field. This gives estimates of every order with the same support,
and a global smooth inverse for every sufficiently small parameter.
-/

open scoped ContDiff NNReal Topology
open Function Filter Set Metric

noncomputable section
namespace LocalPerturbation

abbrev Param (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : E} (χ : ContDiffBump p)

/-- A displacement supported on a fixed ball about the landing. -/
def shift (a : Param E) (x : E) : E := x + χ x • (a.1 + a.2 x)

@[simp] theorem shift_zero : shift χ 0 = id := by
  ext x
  simp [shift]

theorem shift_of_le_dist (a : Param E) {x : E} (hx : χ.rOut ≤ dist x p) :
    shift χ a x = x := by
  simp [shift, χ.zero_of_le_dist hx]

theorem shift_of_mem (a : Param E) {x : E} (hx : x ∈ closedBall p χ.rIn) :
    shift χ a x = x + a.1 + a.2 x := by
  simp [shift, χ.one_of_mem_closedBall hx, add_assoc]

theorem smooth_shift : ContDiff ℝ ∞ (fun z : Param E × E => shift χ z.1 z.2) := by
  exact contDiff_snd.add ((χ.contDiff.comp contDiff_snd).smul
    ((contDiff_fst.comp contDiff_fst).add
      ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd)))

private def field (x : E) : ℝ × E := χ x • ((1 : ℝ), x)

private theorem field_smooth : ContDiff ℝ ∞ (field χ) :=
  χ.contDiff.smul (contDiff_const.prodMk contDiff_id)

private theorem field_compact : HasCompactSupport (field χ) :=
  χ.hasCompactSupport.smul_right (f' := fun x => ((1 : ℝ), x))

private def post (a : Param E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℝ a.1).coprod a.2

omit [FiniteDimensional ℝ E] in
private theorem post_bound (a : Param E) : ‖post a‖ ≤ 2 * ‖a‖ := by
  apply (post a).opNorm_le_bound (mul_nonneg (by norm_num) (norm_nonneg _))
  intro y
  change ‖y.1 • a.1 + a.2 y.2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, mul_comm ‖y.1‖, two_mul, add_mul]
  exact add_le_add (mul_le_mul (norm_fst_le a) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _))
    ((a.2.le_opNorm _).trans (mul_le_mul (norm_snd_le a) (norm_snd_le y)
      (norm_nonneg _) (norm_nonneg _)))

private theorem shift_sub_id (a : Param E) :
    shift χ a - id = post a ∘ field χ := by
  funext x
  simp only [Pi.sub_apply, shift, id_eq, add_sub_cancel_left, comp_apply, field, map_smul]
  change χ x • (a.1 + a.2 x) = χ x • ((1 : ℝ) • a.1 + a.2 x)
  rw [one_smul]

theorem compact_shift_sub_id (a : Param E) : HasCompactSupport (shift χ a - id) := by
  rw [shift_sub_id]
  exact (field_compact χ).comp_left (map_zero _)

omit [FiniteDimensional ℝ E] in
private theorem bound_aux (n : ℕ) {V : E → ℝ × E}
    (hs : HasCompactSupport V) (hn : ContDiff ℝ n V) :
    ∃ C : ℝ, ∀ (a : Param E) (x : E),
      ‖iteratedFDeriv ℝ n (post a ∘ V) x‖ ≤ ‖a‖ * C := by
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hn.continuous_iteratedFDeriv le_rfl)
  refine ⟨2 * C, fun a x => ?_⟩
  rw [(post a).iteratedFDeriv_comp_left hn.contDiffAt le_rfl, ← mul_assoc, mul_comm ‖a‖]
  exact ((post a).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul (post_bound a) (hC x) (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)))

/-- Global estimates for each order, including order zero. -/
theorem derivative_bound (n : ℕ) :
    ∃ C : ℝ, ∀ (a : Param E) (x : E),
      ‖iteratedFDeriv ℝ n (shift χ a - id) x‖ ≤ ‖a‖ * C := by
  simp only [shift_sub_id]
  exact bound_aux n (field_compact χ) (contDiff_infty.mp (field_smooth χ) n)

/-- Uniform convergence in derivative order `n`, even after postcomposing a
fixed homeomorphism of class `Cⁿ` by the perturbation. -/
theorem tendstoUniformly_comp (n : ℕ) {f : E ≃ₜ E} (hf : ContDiff ℝ n f) :
    TendstoUniformly (fun a => iteratedFDeriv ℝ n (shift χ a ∘ f))
      (iteratedFDeriv ℝ n f) (𝓝 0) := by
  have hv := (contDiff_infty.mp (field_smooth χ) n).comp hf
  obtain ⟨C, hC⟩ := bound_aux n ((field_compact χ).comp_homeomorph f) hv
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ a in 𝓝 (0 : Param E), ‖a‖ * C < ε :=
    (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε : ‖(0 : Param E)‖ * C < ε))
  filter_upwards [hsmall] with a ha
  intro x
  have hsplit : shift χ a ∘ f = (f : E → E) + post a ∘ (field χ ∘ f) := by
    rw [← Function.comp_assoc, ← shift_sub_id]
    ext y
    simp
  rw [hsplit, iteratedFDeriv_add_apply hf.contDiffAt
    ((post a).contDiff.comp hv).contDiffAt, dist_comm, dist_eq_norm, add_sub_cancel_left]
  exact (hC a x).trans_lt ha

theorem tendstoUniformly_shift (n : ℕ) :
    TendstoUniformly (fun a => iteratedFDeriv ℝ n (shift χ a))
      (iteratedFDeriv ℝ n (id : E → E)) (𝓝 0) :=
  tendstoUniformly_comp χ n (f := Homeomorph.refl E) contDiff_id

/-- A smooth perturbation of the identity with Lipschitz constant below one
for the displacement is a global diffeomorphism. -/
theorem small_diffeo (u : E → E) (hu : ContDiff ℝ ∞ u)
    {c : ℝ≥0} (hLip : LipschitzWith c u) (hc : c < 1) :
    ∃ H : E ≃ₜ E, (H : E → E) = (fun x => x + u x) ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm := by
  letI := FiniteDimensional.complete ℝ E
  let f := fun x => x + u x
  let I := ContinuousLinearEquiv.refl ℝ E
  have happ : ApproximatesLinearOn f (I : E →L[ℝ] E) univ c := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x - y)‖ ≤ (c : ℝ) * ‖x - y‖
    rw [show x + u x - (y + u y) - (x - y) = u x - u y by abel]
    exact hLip.norm_sub_le x y
  have hcond : Subsingleton E ∨ c < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hs | hs
    · exact Or.inl hs
    right
    change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    simpa using hc
  let H := happ.toHomeomorph f hcond
  have hf : ContDiff ℝ ∞ (H : E → E) := contDiff_id.add hu
  refine ⟨H, rfl, hf, ?_⟩
  have hex : ∀ x, ∃ e : E ≃L[ℝ] E, HasFDerivAt H (e : E →L[ℝ] E) x := by
    intro x
    let D := fderiv ℝ u x
    have hD : HasFDerivAt u D x := (hu.differentiable (by simp) x).hasFDerivAt
    have hbound : ‖D‖ < 1 := (hD.le_of_lipschitz hLip).trans_lt hc
    let A := ContinuousLinearMap.id ℝ E + D
    have hinj : Injective A := by
      intro y z hyz
      by_contra hne
      have hh : A (y - z) = 0 := by rw [map_sub, hyz, sub_self]
      change y - z + D (y - z) = 0 at hh
      have hlt := (D.le_opNorm (y - z)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hbound)
      rw [eq_neg_of_add_eq_zero_right hh, norm_neg] at hlt
      exact lt_irrefl _ hlt
    let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
    exact ⟨e, (hasFDerivAt_id (𝕜 := ℝ) x).add hD⟩
  choose e he using hex
  exact H.contDiff_symm (f₀' := e) he hf

theorem eventually_diffeo :
    ∀ᶠ a in 𝓝 (0 : Param E), ∃ H : E ≃ₜ E, (H : E → E) = shift χ a ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (field_compact χ) (field_smooth χ) (by simp)
  have hsmall : ∀ᶠ a in 𝓝 (0 : Param E), (2 * ‖a‖) * K < 1 :=
    ((continuous_const.mul continuous_norm).mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp : (2 * ‖(0 : Param E)‖) * (K : ℝ) < 1))
  filter_upwards [hsmall] with a ha
  have hlt : ‖post a‖₊ * K < 1 := by
    change ‖post a‖ * (K : ℝ) < 1
    exact (mul_le_mul_of_nonneg_right (post_bound a) K.coe_nonneg).trans_lt ha
  have h := small_diffeo _ ((post a).contDiff.comp (field_smooth χ))
    ((post a).lipschitz.comp hK) hlt
  rw [← shift_sub_id] at h
  simpa only [Pi.sub_apply, id_eq, add_sub_cancel] using h


/-- The perturbed and original orbits agree while the *landings* are outside
the supporting ball. The starting point may be inside. -/
theorem iterate_eq (a : Param E) {f : E → E} {x : E} {n : ℕ}
    (havoid : ∀ j, 0 < j → j ≤ n → χ.rOut ≤ dist (f^[j] x) p) :
    (shift χ a ∘ f)^[n] x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', comp_apply, ih (fun j hj hj' => havoid j hj (Nat.le_succ_of_le hj')),
      ← iterate_succ_apply' f n x]
    exact shift_of_le_dist χ a (havoid _ (Nat.succ_pos _) le_rfl)

/-- The affine correction appears once, on the final landing. -/
theorem iterate_final (a : Param E) {f : E → E} {x : E} {n : ℕ} (hn : 0 < n)
    (havoid : ∀ j, 0 < j → j < n → χ.rOut ≤ dist (f^[j] x) p)
    (hland : f^[n] x ∈ closedBall p χ.rIn) :
    (shift χ a ∘ f)^[n] x = f^[n] x + a.1 + a.2 (f^[n] x) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have hpre := iterate_eq χ a (f := f) (x := x) (n := n)
      (fun j hj hj' => havoid j hj (Nat.lt_succ_of_le hj'))
    rw [iterate_succ_apply', comp_apply, hpre, ← iterate_succ_apply' f n x]
    exact shift_of_mem χ a hland

/-- The orbit identities hold on one neighborhood for *all* affine parameters,
so the return germ and every derivative are determined by this formula. -/
theorem local_return {f : E → E} (hf : Continuous f) {x : E} {n : ℕ} (hn : 0 < n)
    (havoid : ∀ j, 0 < j → j < n → χ.rOut < dist (f^[j] x) p)
    (hland : f^[n] x ∈ ball p χ.rIn) :
    ∀ᶠ y in 𝓝 x, ∀ a : Param E,
      (∀ j, j < n → (shift χ a ∘ f)^[j] y = f^[j] y) ∧
      (shift χ a ∘ f)^[n] y = f^[n] y + a.1 + a.2 (f^[n] y) := by
  have hpre : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, 0 < j.val →
      χ.rOut ≤ dist (f^[j.val] y) p := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < j.val
    · have he : ∀ᶠ y in 𝓝 x, χ.rOut < dist (f^[j.val] y) p :=
        ((hf.iterate j.val).dist continuous_const).continuousAt.eventually
          (lt_mem_nhds (havoid _ hj j.isLt))
      exact he.mono (fun _ hy _ => hy.le)
    · exact Eventually.of_forall (fun _ hy => (hj hy).elim)
  filter_upwards [hpre, (hf.iterate n).continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds_of_mem hland)] with y hy hy'
  intro a
  exact ⟨fun j hj => iterate_eq χ a (fun k hk hk' => hy ⟨k, hk'.trans_lt hj⟩ hk),
    iterate_final χ a hn (fun k hk hk' => hy ⟨k, hk'⟩ hk) hy'⟩

end LocalPerturbation
