import ContactTilt
import OpenDomain

/-!
# A localized tilt on a homoclinic excursion

We require separation of the chosen ball from the image of the local
saddle box and from all intermediate landings along the two orbit legs.
These conditions preserve the local chart, the earlier motion on the
unstable leg, and the later motion on the stable leg.
-/

noncomputable section
open Filter Topology Set Metric Function LocalPerturbation
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p : X} (χ : ContDiffBump p)

theorem protected_germ (a : Param X) {f : X → X} (hf : Continuous f)
    {x : X} {n : ℕ} (ha : ∀ j, 0 < j → j ≤ n → χ.rOut < dist (f^[j] x) p) :
    (shift χ a ∘ f)^[n] =ᶠ[𝓝 x] f^[n] := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have he : ∀ᶠ y in 𝓝 x, χ.rOut < dist (f^[n+1] y) p :=
      ((hf.iterate (n+1)).dist continuous_const).continuousAt.eventually
        (lt_mem_nhds (ha _ (Nat.succ_pos n) le_rfl))
    filter_upwards [he, ih (fun j hj hj' => ha j hj (Nat.le_succ_of_le hj'))] with y hy hy'
    rw [iterate_succ_apply', comp_apply, hy', ← iterate_succ_apply' f n y]
    exact shift_of_le_dist χ a hy.le

/-- A single intervention between two protected orbit segments. -/
theorem through_contact (a : Param X) {f : X → X} (hf : ContDiff ℝ 1 f)
    {x z : X} {k m : ℕ} (hk : 0 < k)
    (hbefore : ∀ j, 0 < j → j < k → χ.rOut < dist (f^[j] x) p)
    (hafter : ∀ j, 0 < j → j ≤ m → χ.rOut < dist (f^[j] z) p)
    (hhit : shift χ a (f^[k] x) = z) :
    (shift χ a ∘ f)^[m+k] x = f^[m] z ∧
    fderiv ℝ ((shift χ a ∘ f)^[m+k]) x =
      (fderiv ℝ (f^[m]) z).comp ((fderiv ℝ (shift χ a) (f^[k] x)).comp
        (fderiv ℝ (f^[k]) x)) := by
  have hstart : (shift χ a ∘ f)^[k] =ᶠ[𝓝 x] shift χ a ∘ f^[k] := by
    cases k with
    | zero => exact (lt_irrefl _ hk).elim
    | succ k =>
      have hpre := protected_germ χ a hf.continuous (x := x) (n := k)
        (fun j hj hj' => hbefore j hj (Nat.lt_succ_of_le hj'))
      filter_upwards [hpre] with y hy
      rw [iterate_succ_apply', comp_apply, hy, comp_apply, iterate_succ_apply']
  have hend := protected_germ χ a hf.continuous hafter
  have hmid : (shift χ a ∘ f)^[k] x = z := hstart.self_of_nhds.trans hhit
  rw [iterate_add]
  constructor
  · rw [comp_apply, hmid, hend.self_of_nhds]
  have hs : Differentiable ℝ (shift χ a) :=
    ((smooth_shift χ).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hD := ((hs (f^[k] x)).hasFDerivAt.comp x
    ((c1_iterate hf k).differentiable one_ne_zero x).hasFDerivAt).congr_of_eventuallyEq hstart
  have hE := ((c1_iterate hf m).differentiable one_ne_zero z).hasFDerivAt.congr_of_eventuallyEq hend
  exact (HasFDerivAt.comp x (by rw [hmid]; exact hE) hD).fderiv


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {F : CrDiffeo r X}

/-- Data of a sequence of nearly tangent excursions outside a saddle chart.
The scalar multiplier in `unstable` permits a reparametrization of the
unstable curve, for instance to keep its tangent vector bounded. The two
leg lengths may vary with the excursion. -/
structure NearContact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : CrDiffeo r X) {p : X} (χ : ContDiffBump p) where
  g : E × ℝ → E × ℝ
  C : LocalModel F g
  H : SaddleBlock g
  outside : ∀ x, ‖x‖ ≤ 1 → χ.rOut < dist (F (C.put x)) p
  a : ℕ → E
  b : ℕ → ℝ
  k : ℕ → ℕ
  m : ℕ → ℕ
  z : ℕ → X
  u : ℕ → X
  v : ℕ → X
  d : X
  ha : ∀ n, ‖a n‖ ≤ 1
  hb : ∀ n, ‖b n‖ ≤ 1
  off : ∀ n, a n ≠ 0
  pos : ∀ n, 0 < k n
  approach : Tendsto (fun n => (⇑F)^[k n] (C.put (0, b n))) atTop (𝓝 p)
  target : Tendsto z atTop (𝓝 p)
  dirU : Tendsto u atTop (𝓝 d)
  dirV : Tendsto v atTop (𝓝 d)
  nonzero : d ≠ 0
  before : ∀ n j, 0 < j → j < k n → χ.rOut < dist ((⇑F)^[j] (C.put (0, b n))) p
  after : ∀ n j, 0 < j → j ≤ m n → χ.rOut < dist ((⇑F)^[j] (z n)) p
  lands : ∀ n, (⇑F)^[m n] (z n) = C.put (a n, 0)
  unstable : ∀ n, ∃ c : ℝ, fderiv ℝ ((⇑F)^[k n]) (C.put (0, b n))
    (fderiv ℝ C.put (0, b n) (0, 1)) = c • u n
  stable : ∀ n, (fderiv ℝ C.get (C.put (a n, 0))
    (fderiv ℝ ((⇑F)^[m n]) (z n) (v n))).2 = 0

namespace NearContact
variable {χ : ContDiffBump p} (A : NearContact E F χ)

/-- The local dynamics is unaltered, even at the level of germs. -/
def model (a : Param X) : LocalModel (shift χ a ∘ F) A.g where
  put := A.C.put
  get := A.C.get
  jet := A.C.jet
  invJet := A.C.invJet
  left := A.C.left
  right := A.C.right
  motion := by
    intro x hx
    have hc := F.homeo.continuous.continuousAt.comp (A.C.jet x hx).continuousAt
    have hstay : ∀ᶠ y in 𝓝 x, χ.rOut < dist (F (A.C.put y)) p :=
      (hc.dist continuousAt_const).eventually (lt_mem_nhds (A.outside x hx))
    filter_upwards [hstay, A.C.motion x hx] with y hy he
    exact (shift_of_le_dist χ a hy.le).trans he

theorem loop (hr : 1 ≤ r) (n : ℕ) (a : Param X)
    (hpoint : shift χ a ((⇑F)^[A.k n] (A.C.put (0, A.b n))) = A.z n)
    (hdir : fderiv ℝ (shift χ a) ((⇑F)^[A.k n] (A.C.put (0, A.b n))) (A.u n) = A.v n) :
    Nonempty (ChartLoop E (shift χ a ∘ F)) := by
  have hf : ContDiff ℝ 1 F := F.regular.of_le (by exact_mod_cast hr)
  obtain ⟨hhit, hjet⟩ := through_contact χ a hf (A.pos n) (A.before n) (A.after n) hpoint
  refine ⟨⟨A.g, A.model a, A.H, A.a n, A.b n, A.m n + A.k n, A.ha n, A.hb n,
    A.off n, Nat.add_pos_right _ (A.pos n), hhit.trans (A.lands n), ?_⟩⟩
  obtain ⟨c, hc⟩ := A.unstable n
  simp only [model, hjet, ContinuousLinearMap.comp_apply, hc, map_smul, hdir,
    Prod.smul_snd, A.stable n, smul_zero]

/-- Approximate first-order contacts imply membership in the closure of
genuine chart loops in the forward Cʳ topology. -/
theorem mem_closure (hr : 1 ≤ r) (A : NearContact E F χ) :
    F ∈ closure (CrDiffeo.loops r X E) := by
  obtain ⟨a, ha, he⟩ := contact_tilt χ A.approach A.target A.dirU A.dirV A.nonzero
  apply mem_closure_of_tendsto ((CrDiffeo.tendsto_perturb χ F).comp ha)
  filter_upwards [he, ha.eventually (CrDiffeo.eventually_perturb χ F)] with n hn hf
  change Nonempty (ChartLoop E (⇑(CrDiffeo.perturb χ F (a n))))
  rw [hf]
  exact A.loop hr n (a n) hn.1 hn.2

/-- On an open set it suffices to approximate the two contact jets on a
dense set of maps. All sink and Baire assertions follow. -/
theorem coexistence [FiniteDimensional ℝ E] (hr : 1 ≤ r)
    {U : Set (CrDiffeo r X)} (hU : IsOpen U)
    (hd : Dense {f : U | ∃ (p : X) (χ : ContDiffBump p), Nonempty (NearContact E f.val χ)}) :
    Coexistence (fun f : U => (f.val : X → X)) univ := by
  apply CrDiffeo.open_of_closure (E := E) hr hU
  intro f hf
  have hs : IsClosed {g : U | g.val ∈ closure (CrDiffeo.loops r X E)} :=
    isClosed_closure.preimage continuous_subtype_val
  apply hs.closure_subset_iff.mpr _ (hd ⟨f, hf⟩)
  rintro g ⟨p, χ, ⟨A⟩⟩
  exact A.mem_closure hr

end NearContact
end Newhouse

