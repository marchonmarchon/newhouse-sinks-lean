import DiffeoTopology
import JointRegularity

/-!
# Compact localization of a smooth isotopy

For any jointly smooth family of diffeomorphisms on a finite-dimensional
real normed space, the transition between any two members can be realized
on a prescribed compact set by a compactly supported smooth diffeomorphism.
Only the inverse at each fixed parameter needs to be smooth.
-/

noncomputable section
open Set Filter Topology Function Metric LocalPerturbation
open scoped ContDiff NNReal
namespace Newhouse.Localization

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The prescribed correspondence on K is realized by a smooth change
of coordinates which is the identity outside some closed ball. -/
def Join (K : Set E) (f g : E → E) : Prop :=
  ∃ (H : E ≃ₜ E) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
    (∀ x ∉ closedBall (0 : E) R, H x = x) ∧ ∀ x ∈ K, H (f x) = g x

variable {K : Set E} {f g h : E → E}

theorem Join.refl (K : Set E) (f : E → E) : Join K f f :=
  ⟨Homeomorph.refl E,1,one_pos,contDiff_id,contDiff_id,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Join.symm (h : Join K f g) : Join K g f := by
  obtain ⟨H,R,hR,hf,hg,hfix,he⟩ := h
  refine ⟨H.symm,R,hR,hg,hf,fun x hx => ?_,fun x hx => ?_⟩
  · exact H.symm_apply_eq.mpr (hfix x hx).symm
  · exact H.symm_apply_eq.mpr (he x hx).symm

theorem Join.trans (h₁ : Join K f g) (h₂ : Join K g h) : Join K f h := by
  obtain ⟨F,R,hR,hf,hi,hfix,he⟩ := h₁
  obtain ⟨G,S,_,hg,hj,hfix',he'⟩ := h₂
  refine ⟨F.trans G, max R S, lt_max_of_lt_left hR, hg.comp hf, hi.comp hj, ?_, ?_⟩
  · intro x hx
    change G (F x) = x
    rw [hfix x (fun h => hx (closedBall_subset_closedBall (le_max_left _ _) h))]
    exact hfix' x (fun h => hx (closedBall_subset_closedBall (le_max_right _ _) h))
  · intro x hx
    change G (F (f x)) = h x
    rw [he x hx,he' x hx]

variable [FiniteDimensional ℝ E]

/-- A family of smooth displacements vanishing outside one ball and
identically zero at p has Lipschitz constant at most 1/2 near p. -/
theorem small_displacements {u : P → E → E} {p : P} {R : ℝ}
    (hu : ContDiff ℝ ∞ (fun z : P × E => u z.1 z.2))
    (hzero : ∀ x, u p x = 0)
    (hoff : ∀ q x, x ∉ closedBall (0 : E) R → u q x = 0) :
    ∀ᶠ q in 𝓝 p, LipschitzWith (1/2 : ℝ≥0) (u q) := by
  have hd := StateC1.of_joint (F := u) hu
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ closedBall (0 : E) R, ‖fderiv ℝ (u q) x‖ < 1/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    apply (isOpen_lt hd.deriv.norm continuous_const).mem_nhds
    change ‖fderiv ℝ (u p) x‖ < 1/2
    rw [show u p = fun _ => 0 from funext hzero,fderiv_const_apply]
    norm_num
  filter_upwards [he] with q hq
  apply lipschitzWith_of_nnnorm_fderiv_le (hd.diff q)
  intro x
  rw [← NNReal.coe_le_coe,coe_nnnorm]
  by_cases hx : x ∈ closedBall (0 : E) R
  · simpa using (hq x hx).le
  have hz : u q =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_mem_set.mpr (isClosed_closedBall.isOpen_compl.mem_nhds hx)).mono (fun y hy => hoff q y hy)
  rw [hz.fderiv_eq,fderiv_const_apply]
  simp

variable {F : P → E → E}

/-- Localization of a single sufficiently small increment. -/
theorem local_join (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2)) (p : P)
    (hi : ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (F p) ∧ RightInverse g (F p)) :
    ∀ᶠ q in 𝓝 p, Join K (F p) (F q) := by
  obtain ⟨g,hg,hl,hr⟩ := hi
  have hc : Continuous (F p) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R,hR,hb⟩ := (hK.image hc).isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : E) := ⟨R,R+1,hR,by linarith⟩
  let u := fun (q : P) (x : E) => χ x • (F q (g x) - x)
  have hu : ContDiff ℝ ∞ (fun z : P × E => u z.1 z.2) :=
    (χ.contDiff.comp contDiff_snd).smul
      ((hf.comp (contDiff_fst.prodMk (hg.comp contDiff_snd))).sub contDiff_snd)
  have hz : ∀ x, u p x = 0 := by intro x; simp [u,hr x]
  have ho (q : P) (x : E) (hx : x ∉ closedBall (0 : E) χ.rOut) : u q x = 0 := by
    simp only [u,χ.zero_of_le_dist (lt_of_not_ge hx).le,zero_smul]
  filter_upwards [small_displacements (u := u) hu hz ho] with q hq
  have huq : ContDiff ℝ ∞ (u q) := hu.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨H,he,hH,hI⟩ := small_diffeo (u q) huq hq (by norm_num)
  refine ⟨H,χ.rOut,hR.trans χ.rIn_lt_rOut,hH,hI,?_,?_⟩
  · intro x hx
    simp only [he,ho q x hx,add_zero]
  · intro x hx
    rw [he]
    have hx' : F p x ∈ closedBall (0 : E) χ.rIn := hb (mem_image_of_mem _ hx)
    simp [u,χ.one_of_mem_closedBall hx',hl x]

/-- The equivalence classes of realizable transitions are both open and
closed in the parameter space. -/
theorem join (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (hi : ∀ p, ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (F p) ∧ RightInverse g (F p))
    (p q : P) : Join K (F p) (F q) := by
  let S := {t | Join K (F p) (F t)}
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (local_join hK hf t (hi t)).mono (fun _ h => fun hx => ht (Join.trans hx h.symm))
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (local_join hK hf t (hi t)).mono (fun _ h => Join.trans ht h)
  exact (show q ∈ S by rw [hc.eq_univ ⟨p,Join.refl K (F p)⟩]; trivial)

/-- A family through the identity gives a supported representative of
every member on every prescribed compact set. -/
theorem localize (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (hi : ∀ p, ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (F p) ∧ RightInverse g (F p))
    {p : P} (hp : ∀ x, F p x = x) (q : P) :
    ∃ (H : E ≃ₜ E) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
      (∀ x ∉ closedBall (0 : E) R, H x = x) ∧ EqOn H (F q) K := by
  obtain ⟨H,R,hR,hH,hI,hfix,he⟩ := join hK hf hi p q
  exact ⟨H,R,hR,hH,hI,hfix,fun x hx => by simpa only [hp x] using he x hx⟩

end Newhouse.Localization
