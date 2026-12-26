import ManifoldPass
import ChartTransport
/-!
# Pulling the horizontal projection back along an invariant graph

At time n project onto the base coordinate and return by the derivative
of the inverse base map. These finite-time projections are exact on the
tangent graph. The normal-contraction estimate makes their differences
decay uniformly, independently of the starting point.
-/

noncomputable section
open Function Set Filter Topology
namespace Newhouse.ManifoldTarget.GraphLift
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}

structure Data (F : CrDiffeo r (X × Y)) (G : CrDiffeo 1 X) (g : X → Y) (L : ℝ) : Prop where
  reg : 1 ≤ r
  smooth : ContDiff ℝ 1 g
  slope : ∀ x, ‖fderiv ℝ g x‖ ≤ 1
  invariant : ∀ x, F (x,g x) = (G x,g (G x))
  bound : 4 ≤ L
  inverse : ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ L
  vertical : ∀ x y, ‖fderiv ℝ (⇑F) (x,g x) (0,y)‖ ≤ (1/(10*L))*‖y‖

def embed (g : X → Y) (x : X) := (x,g x)
def tang (g : X → Y) (x : X) := fderiv ℝ (embed g) x
def normal (g : X → Y) (x : X) (z : X × Y) := z - tang g x z.1
def proj (F : CrDiffeo r (X × Y)) (G : CrDiffeo 1 X) (g : X → Y) :
    ℕ → X → (X × Y →L[ℝ] X)
  | 0, _ => ContinuousLinearMap.fst ℝ X Y
  | n+1, x => (fderiv ℝ (⇑G.homeo.symm) (G x)).comp
      ((proj F G g n (G x)).comp (fderiv ℝ (⇑F) (embed g x)))

namespace Data
variable {F : CrDiffeo r (X × Y)} {G : CrDiffeo 1 X} {g : X → Y} {L : ℝ}
    (H : Data F G g L)
include H

theorem regF : ContDiff ℝ 1 (⇑F) := F.regular.of_le (by exact_mod_cast H.reg)
omit H [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem regG (G : CrDiffeo 1 X) : ContDiff ℝ 1 (⇑G) := G.regular.of_le (by simp)
omit H [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem regI (G : CrDiffeo 1 X) : ContDiff ℝ 1 (⇑G.homeo.symm) := G.inverse_regular.of_le (by simp)
theorem regE : ContDiff ℝ 1 (embed g) := contDiff_id.prodMk H.smooth

theorem motion (n : ℕ) (x : X) : (⇑F)^[n] (embed g x) = embed g ((⇑G)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    exact H.invariant _

theorem tangent (x v : X) : tang g x v = (v,fderiv ℝ g x v) := by
  have hd : HasFDerivAt (embed g)
      ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ g x)) x :=
    (hasFDerivAt_id x).prodMk ((H.smooth.differentiable one_ne_zero x).hasFDerivAt)
  rw [tang,hd.fderiv]
  rfl

theorem intertwine (x v : X) :
    fderiv ℝ (⇑F) (embed g x) (tang g x v) =
      tang g (G x) (fderiv ℝ (⇑G) x v) := by
  have he : (⇑F) ∘ embed g = embed g ∘ (⇑G) := funext H.invariant
  have hd := congrArg (fun h => fderiv ℝ h x) he
  dsimp only at hd
  rw [fderiv_comp _ (H.regF.differentiable one_ne_zero _) (H.regE.differentiable one_ne_zero _),
    fderiv_comp _ (H.regE.differentiable one_ne_zero _) ((regG G).differentiable one_ne_zero _)] at hd
  exact DFunLike.congr_fun hd v

omit H [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem inverse_left (G : CrDiffeo 1 X) (x v : X) :
    fderiv ℝ (⇑G.homeo.symm) (G x) (fderiv ℝ (⇑G) x v) = v := by
  have hd := (((regI G).differentiable one_ne_zero (G x)).hasFDerivAt.comp x
    ((regG G).differentiable one_ne_zero x).hasFDerivAt)
  rw [show (⇑G.homeo.symm) ∘ (⇑G) = id from funext G.homeo.symm_apply_apply] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) v

omit H [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem inverse_right (G : CrDiffeo 1 X) (x v : X) :
    fderiv ℝ (⇑G) x (fderiv ℝ (⇑G.homeo.symm) (G x) v) = v := by
  have hd := (((regG G).differentiable one_ne_zero (G.homeo.symm (G x))).hasFDerivAt.comp (G x)
    ((regI G).differentiable one_ne_zero (G x)).hasFDerivAt)
  rw [show (⇑G) ∘ (⇑G.homeo.symm) = id from funext G.homeo.apply_symm_apply,
    G.homeo.symm_apply_apply] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id (G x))) v

theorem normal_eq (x : X) (z : X × Y) :
    normal g x z = (0,z.2 - fderiv ℝ g x z.1) := by
  rw [normal,H.tangent]
  exact Prod.ext (sub_self _) rfl

theorem normal_bound (x : X) (z : X × Y) : ‖normal g x z‖ ≤ 2*‖z‖ := by
  rw [H.normal_eq,Prod.norm_mk (0:X),norm_zero,max_eq_right (norm_nonneg _)]
  have hd := (fderiv ℝ g x).le_of_opNorm_le (H.slope x) z.1
  exact (norm_sub_le _ _).trans (by linarith [norm_snd_le z,norm_fst_le z])

theorem step (x : X) (z : X × Y) :
    ‖fderiv ℝ (⇑F) (embed g x) (normal g x z)‖ ≤ (1/(10*L))*‖normal g x z‖ := by
  rw [H.normal_eq,Prod.norm_mk (0:X),norm_zero,max_eq_right (norm_nonneg _)]
  exact H.vertical _ _

theorem cost (x : X) (z : X × Y) :
    L * ‖fderiv ℝ (⇑F) (embed g x) (normal g x z)‖ ≤ (1/5)*‖z‖ := by
  have hl : 0 < L := by linarith [H.bound]
  refine (mul_le_mul_of_nonneg_left (H.step x z) hl.le).trans ?_
  rw [← mul_assoc,show L * (1/(10*L)) = 1/10 by field_simp]
  linarith [H.normal_bound x z]

theorem proj_cont (n : ℕ) : Continuous (proj F G g n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (((regI G).continuous_fderiv one_ne_zero).comp (regG G).continuous).clm_comp
      ((ih.comp (regG G).continuous).clm_comp
        ((H.regF.continuous_fderiv one_ne_zero).comp H.regE.continuous))

theorem retract (n : ℕ) (x v : X) : proj F G g n x (tang g x v) = v := by
  induction n generalizing x v with
  | zero =>
    rw [H.tangent]
    rfl
  | succ n ih =>
    rw [proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      H.intertwine,ih,(inverse_left G)]

theorem update (n : ℕ) (x : X) (z : X × Y) :
    proj F G g (n+1) x z = z.1 + fderiv ℝ (⇑G.homeo.symm) (G x)
      (proj F G g n (G x) (fderiv ℝ (⇑F) (embed g x) (normal g x z))) := by
  have he : z = tang g x z.1 + normal g x z := (add_sub_cancel _ _).symm
  exact (congrArg (proj F G g (n+1) x) he).trans (by rw [map_add,H.retract]; rfl)

theorem proj_base (n : ℕ) (x : X) (z : X × Y) :
    ‖proj F G g n x z - z.1‖ ≤ ‖z‖ := by
  induction n generalizing x z with
  | zero => simp [proj]
  | succ n ih =>
    let w := fderiv ℝ (⇑F) (embed g x) (normal g x z)
    have hh : ‖proj F G g n (G x) w‖ ≤ 2*‖w‖ := by
      have hi := ih (G x) w
      linarith [norm_sub_norm_le (proj F G g n (G x) w) w.1,norm_fst_le w]
    rw [H.update,add_sub_cancel_left]
    refine ((fderiv ℝ (⇑G.homeo.symm) (G x)).le_of_opNorm_le (H.inverse _) _).trans ?_
    refine (mul_le_mul_of_nonneg_left hh (by linarith [H.bound])).trans ?_
    have hc : L*‖w‖ ≤ 1/5*‖z‖ := H.cost x z
    linarith [norm_nonneg z]

/-- Uniform truncation, even when the base point varies with n. -/
theorem proj_diff (m n : ℕ) (hm : m ≤ n) (x : X) (z : X × Y) :
    ‖proj F G g n x z - proj F G g m x z‖ ≤ (1/5:ℝ)^m * ‖z‖ := by
  induction m generalizing n x z with
  | zero =>
    rw [pow_zero,one_mul]
    exact H.proj_base n x z
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      let w := fderiv ℝ (⇑F) (embed g x) (normal g x z)
      have hi := ih n (by omega) (G x) w
      rw [H.update,H.update m,add_sub_add_left_eq_sub,← map_sub]
      refine ((fderiv ℝ (⇑G.homeo.symm) (G x)).le_of_opNorm_le (H.inverse _) _).trans ?_
      refine (mul_le_mul_of_nonneg_left hi (by linarith [H.bound])).trans ?_
      rw [pow_succ,mul_assoc,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (H.cost x z) (by positivity)

theorem proj_dist (m n : ℕ) (hm : m ≤ n) (x : X) :
    dist (proj F G g n x) (proj F G g m x) ≤ (1/5:ℝ)^m := by
  rw [dist_eq_norm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (H.proj_diff m n hm x)

/-- The entrance covector can be transported by a single limiting
surjection onto the base tangent space. -/
theorem limit [CompleteSpace X] {a : ℕ → X} {q : X} (ha : Tendsto a atTop (𝓝 q)) :
    ∃ B : (X × Y) →L[ℝ] X, Tendsto (fun n => proj F G g n (a n)) atTop (𝓝 B) ∧
      ∀ v, B (tang g q v) = v := by
  have hc : CauchySeq (fun n => proj F G g n (a n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/5 by norm_num) (by norm_num)).eventually_lt_const
      (show (0:ℝ) < ε/4 by positivity)).exists
    have ht := ((H.proj_cont k).tendsto q).comp ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (ε/4) (by positivity))
    have he (n : ℕ) (hn : max N k ≤ n) :
        dist (proj F G g n (a n)) (proj F G g k q) < ε/2 := by
      refine (dist_triangle _ (proj F G g k (a n)) _).trans_lt ?_
      have h' : dist (proj F G g k (a n)) (proj F G g k q) < ε/4 := hN n (by omega)
      linarith [H.proj_dist k n (by omega) (a n)]
    refine ⟨max N k,fun m hm n hn => ?_⟩
    exact (dist_triangle_right _ _ (proj F G g k q)).trans_lt (by
      simpa only [add_halves] using add_lt_add (he m hm) (he n hn))
  obtain ⟨B,hB⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨B,hB,fun v => ?_⟩
  have ht : Tendsto (fun n => tang g (a n)) atTop (𝓝 (tang g q)) :=
    ((H.regE.continuous_fderiv one_ne_zero).tendsto q).comp ha
  exact tendsto_nhds_unique
    (apply_limit hB (apply_limit ht (tendsto_const_nhds (x := v))))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (H.retract n (a n) v).symm))

end Data
end Newhouse.ManifoldTarget.GraphLift
