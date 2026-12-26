import LongExcursion

/-!
# Transporting long-pass estimates to physical coordinates

The entrance and exit changes of basis may differ. The derivative
calculation below only uses the two end changes, even when the
number of iterates is arbitrarily large.
-/
noncomputable section
open Filter Topology Function Set Metric
namespace Newhouse

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma comp_limit {A : ℕ → Y →L[ℝ] Z} {B : Y →L[ℝ] Z} {x : ℕ → X →L[ℝ] Y} {u : X →L[ℝ] Y}
    (hA : Tendsto A atTop (𝓝 B)) (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun i => (A i).comp (x i)) atTop (𝓝 (B.comp u)) := by
  have h : Continuous (fun z : (Y →L[ℝ] Z) × (X →L[ℝ] Y) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (h.tendsto _).comp (hA.prodMk_nhds hx)

def RankProfile.transport {J : ℕ → X →L[ℝ] X} {m : X →L[ℝ] ℝ} {u : X}
    (D : RankProfile J m u) {K : ℕ → Y →L[ℝ] Y}
    {A : ℕ → X →L[ℝ] Y} {B : ℕ → Y →L[ℝ] X} {L : X →L[ℝ] Y} {M : Y →L[ℝ] X}
    (hA : Tendsto A atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 M))
    (hK : ∀ᶠ n in atTop, K n = (A n).comp ((J n).comp (B n))) :
    RankProfile K (m.comp M) (L u) where
  P n := (A n).comp ((D.P n).comp (B n))
  t := D.t
  cov n := (D.cov n).comp (B n)
  dir n := A n (D.dir n)
  small := by simpa using comp_limit hA (comp_limit D.small hB)
  mixed := by simpa only [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero] using
      comp_limit hA (comp_limit D.mixed hB)
  first := comp_limit D.first hB
  last := apply_limit hA D.last
  decomp := by
    filter_upwards [hK,D.decomp] with n hn he
    intro z
    simp only [hn,ContinuousLinearMap.comp_apply,he,map_add,map_smul]

/-- The chart and inverse are total functions with only local requirements.
This does not require a global straightening of the dynamical system. -/
structure LocalModel (f : Y → Y) (g : X → X) where
  put : X → Y
  get : Y → X
  jet : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 put x
  invJet : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 get (put x)
  left : ∀ x, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, get (put z) = z
  right : ∀ x, ‖x‖ ≤ 1 → ∀ᶠ y in 𝓝 (put x), put (get y) = y
  motion : ∀ x, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, f (put z) = put (g z)

namespace LocalModel
variable {f : Y → Y} {g : X → X} (C : LocalModel f g)

theorem undo {x : X} (hx : ‖x‖ ≤ 1) : C.get (C.put x) = x :=
  (C.left x hx).self_of_nhds

theorem dUndo {x : X} (hx : ‖x‖ ≤ 1) (u : X) :
    fderiv ℝ C.get (C.put x) (fderiv ℝ C.put x u) = u := by
  have h := ((C.invJet x hx).differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((C.jet x hx).differentiableAt one_ne_zero).hasFDerivAt
  have h' : HasFDerivAt (C.get ∘ C.put) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (C.left x hx)
  exact DFunLike.congr_fun (h.unique h') u

theorem germ (hg : ∀ x, ‖x‖ ≤ 1 → DifferentiableAt ℝ g x)
    (x : X) (n : ℕ) (h : ∀ j ≤ n, ‖g^[j] x‖ ≤ 1) :
    (∀ᶠ z in 𝓝 x, f^[n] (C.put z) = C.put (g^[n] z)) ∧ DifferentiableAt ℝ (g^[n]) x := by
  induction n with
  | zero => exact ⟨Eventually.of_forall fun _ => rfl,differentiableAt_id⟩
  | succ n ih =>
    obtain ⟨he,hd⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    rw [iterate_succ',iterate_succ']
    refine ⟨?_,(hg _ (h n (Nat.le_succ _))).comp _ hd⟩
    filter_upwards [he,hd.continuousAt.eventually (C.motion _ (h n (Nat.le_succ _)))] with z hz ht
    simp only [comp_apply,hz,ht]

end LocalModel
end Newhouse
