import UniformChange
import GraphData
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Graph Metric
open scoped ContDiff
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {r : ℕ} {A : CrDiffeo 2 Plane} {L ε δ : ℝ}

/-- The derivative error is small globally. Only a bounded range of
transverse coordinates is used in the value estimate. -/
theorem product_estimates (hr : 2 ≤ r)
    (B : CrDiffeo r (Plane × Y)) (hB : ∀ p, B p = (A p.1,δ • p.2))
    (hL : 4 ≤ L) (hi : ∀ x z, ‖A.homeo.symm x - A.homeo.symm z‖ ≤ L * ‖x-z‖)
    (ha : ∀ x z, ‖fderiv ℝ (⇑A) x - fderiv ℝ (⇑A) z‖ ≤ L * ‖x-z‖)
    (he : 0 ≤ ε) (hs : 1000 * L^4 * ε ≤ 1) (hd : 0 < δ) (hde : 2*δ ≤ ε)
    {K : Set (Plane × Y)} (hk : IsCompact K) :
    ∀ᶠ F : CrDiffeo r (Plane × Y) in 𝓝 B, (∀ z ∉ K, F z = B z) → Bounds F A L ε := by
  filter_upwards [uniform_change hr B hk hd] with F hf
  intro h
  obtain ⟨hv,hf',hl⟩ := hf h
  let P : Plane × Y →L[ℝ] Plane × Y :=
    (0 : Plane × Y →L[ℝ] Plane).prod (δ • ContinuousLinearMap.snd ℝ Plane Y)
  have hP (z : Plane × Y) : ‖P z‖ ≤ δ * ‖z.2‖ := by
    change ‖((0:Plane),δ • z.2)‖ ≤ _
    simp [Prod.norm_def, norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    positivity
  have hP' : ‖P‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hd.le
    exact fun z => (hP z).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) hd.le)
  have heq : err F A = (⇑F - ⇑B) + ⇑P := by
    funext z
    rw [err, Pi.add_apply, Pi.sub_apply,hB]
    change F z - (A z.1,0) = F z - (A z.1,δ • z.2) + (0,δ • z.2)
    ext <;> simp
  have hdf (f : CrDiffeo r (Plane × Y)) := f.regular.differentiable (by simpa using (by omega : r ≠ 0))
  have hd' (z : Plane × Y) : fderiv ℝ (err F A) z = fderiv ℝ (⇑F - ⇑B) z + P := by
    rw [heq]
    exact ((((hdf F).sub (hdf B)) z).hasFDerivAt.add P.hasFDerivAt).fderiv
  refine ⟨by omega,hL,he,hs,hi,ha,?_,?_,?_⟩
  · intro p hp
    rw [heq, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (hv p) (hP p)).trans ?_)
    nlinarith
  · intro p
    rw [hd']
    exact (norm_add_le _ _).trans ((add_le_add (hf' p) hP').trans (by linarith))
  · intro p q
    rw [hd',hd',add_sub_add_right_eq_sub]
    exact (hl p q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem choose_constants (hL : 4 ≤ L) :
    ∃ ε δ : ℝ, 0 ≤ ε ∧ ε ≤ 1/1000000 ∧ 1000 * L^4 * ε ≤ 1 ∧
      0 < δ ∧ δ ≤ 1 ∧ 2*δ ≤ ε := by
  have hL' : 0 < L := by linarith
  let ε := min (1/1000000) (1/(1000*L^4))
  have hp : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1/1000000 := min_le_left _ _
  refine ⟨ε,ε/2,hp.le,he,?_,by positivity,by linarith,by linarith⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 1000*L^4)]
  exact min_le_right _ _

end LinkedHorseshoe.Flex
