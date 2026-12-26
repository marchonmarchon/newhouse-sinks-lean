import GraphSplit

/-!
# Lifting the long pass to an invariant graph

The full derivative contains an additional transverse remainder.
Its exponential decay absorbs the growth of the single dominant
coefficient. No convergence rate for the entrance and exit is needed.
-/
noncomputable section
open Function Set Filter Topology

namespace Newhouse
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}

/-- A vanishing additive remainder is admissible if its product with
the expanding scale also tends to zero. -/
def RankProfile.add_remainder {J K E : ℕ → X →L[ℝ] X} {m : X →L[ℝ] ℝ} {u : X}
    (D : RankProfile J m u)
    (he : ∀ n, E n = K n - J n) (hs : Tendsto E atTop (𝓝 0))
    (hm : Tendsto (fun n => D.t n • E n) atTop (𝓝 0)) :
    RankProfile K m u where
  P n := D.P n + E n
  t := D.t
  cov := D.cov
  dir := D.dir
  small := by simpa using D.small.add hs
  mixed := by simpa only [smul_add,zero_add] using D.mixed.add hm
  first := D.first
  last := D.last
  decomp := by
    filter_upwards [D.decomp] with n hn
    intro z
    rw [ContinuousLinearMap.add_apply, he, ContinuousLinearMap.sub_apply, hn]
    abel

namespace ManifoldTarget
namespace GraphLift.Data
variable {F : CrDiffeo r (X × Y)} {G : CrDiffeo 1 X} {g : X → Y} {L C : ℝ}
    (H : Data F G g L) {V : Set X}

include H in
theorem profile (D : PassData G V)
    (ht : ∀ᶠ n : ℕ in atTop, |D.profile.t n| ≤ C*3^n)
    {B : (X × Y) →L[ℝ] X}
    (hB : Tendsto (fun n => proj F G g n (D.x n)) atTop (𝓝 B)) :
    Nonempty (RankProfile (passJac F (fun n => embed g (D.x n)))
      (D.m.comp B) (tang g D.w D.u)) := by
  let A := fun n => tang g ((⇑G)^[n] (D.x n))
  let J := fun n => (A n).comp ((passJac G D.x n).comp (proj F G g n (D.x n)))
  let E := fun n => residual F G g n (D.x n)
  have hA : Tendsto A atTop (𝓝 (tang g D.w)) :=
    ((H.regE.continuous_fderiv one_ne_zero).tendsto D.w).comp D.exit
  let T := D.profile.transport (K := J) hA hB (Eventually.of_forall fun _ => rfl)
  have hs : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => H.bound_residual n (D.x n))
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/5 by norm_num) (by norm_num)).const_mul 2
  have hm : Tendsto (fun n => D.profile.t n • E n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (2*C)*(3/5:ℝ)^n)
    · filter_upwards [ht] with n hn
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul hn (H.bound_residual n (D.x n)) (norm_nonneg _)
        ((abs_nonneg _).trans hn)).trans_eq ?_
      rw [show (3:ℝ)/5 = 3*(1/5) by norm_num, mul_pow]
      ring
    · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)).const_mul (2*C)
  exact ⟨T.add_remainder (E := E) (fun _ => rfl) hs hm⟩

end GraphLift.Data
open GraphLift

/-- A separated long pass in the base lifts to the ambient product.
The bound on the vertical columns is along the graph alone. The
base regularity used in this argument is C¹. -/
theorem lift_graph_pass [CompleteSpace X]
    {F : CrDiffeo r (X × Y)} {G : CrDiffeo 1 X} {g : X → Y}
    {L C : ℝ} {V : Set X} (hr : 1 ≤ r) (hg : ContDiff ℝ 1 g)
    (hb : ∀ x, ‖g x‖ ≤ 1) (hd : ∀ x, ‖fderiv ℝ g x‖ ≤ 1)
    (hinv : ∀ x, F (x,g x) = (G x,g (G x))) (hL : 4 ≤ L)
    (hG : ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ L)
    (hF : ∀ x y, ‖fderiv ℝ (⇑F) (x,g x) (0,y)‖ ≤ (1/(10*L))*‖y‖)
    (D : PassData G V) (ht : ∀ᶠ n : ℕ in atTop, |D.profile.t n| ≤ C*3^n) :
    Nonempty (PassData F (V ×ˢ Metric.ball (0:Y) (3/2))) := by
  let H : Data F G g L := ⟨hr,hg,hd,hinv,hL,hG,hF⟩
  obtain ⟨B,hB,hproj⟩ := H.limit D.entry
  obtain ⟨P⟩ := H.profile D ht hB
  refine ⟨⟨embed g D.q,embed g D.w,tang g D.w D.u,D.m.comp B,
    fun n => embed g (D.x n),Prod.fst ⁻¹' D.O,D.opened.preimage continuous_fst,D.inside,
    (H.regE.continuous.tendsto _).comp D.entry,?_,?_,?_,P,?_,?_,?_⟩⟩
  · exact ((H.regE.continuous.tendsto _).comp D.exit).congr'
      (Eventually.of_forall fun n => (H.motion n (D.x n)).symm)
  · intro n j hj
    rw [H.motion]
    refine ⟨D.loc n j hj,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact (hb _).trans_lt (by norm_num)
  · intro n j hj hj'
    rw [H.motion]
    exact D.miss n j hj hj'
  · obtain ⟨e,d,he,hd'⟩ := D.dual
    refine ⟨tang g D.q e,d.comp (ContinuousLinearMap.fst ℝ X Y),?_,?_⟩
    · rw [ContinuousLinearMap.comp_apply,hproj,he]
    · rw [H.tangent]
      exact hd'
  · exact (show F (embed g D.w) = embed g (G D.w) from hinv _).trans
      (congrArg (embed g) D.contact)
  · rw [ContinuousLinearMap.comp_apply,H.intertwine,D.contact,hproj,D.tangent]

end ManifoldTarget
end Newhouse
