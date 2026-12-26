import DiffeoJets
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The Baire property for the forward compact-open Cʳ topology

For positive finite r, the jets of Cʳ diffeomorphisms form a dense Gδ in
their closure. On each fixed closed ball we impose injectivity,
nonsingularity, and coverage of the ball by the image of the whole space.
Each diffeomorphism belongs to the interior of all three conditions.
-/

open scoped ContDiff Topology Uniformity
open Function Filter Set Metric TopologicalSpace

noncomputable section
namespace Newhouse.CrDiffeo

variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {r : ℕ} {F : P → X → X} {p : P}

omit [NormedSpace ℝ X] in
private theorem compact_eventually {K : Set X} (hK : IsCompact K) {Q : P → X → Prop}
    (h : ∀ y ∈ K, ∀ᶠ t : P × X in 𝓝 (p, y), Q t.1 t.2) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ K, Q q y := by
  have hsub : {p} ×ˢ K ⊆ interior {t : P × X | Q t.1 t.2} := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    obtain rfl : q = p := hq
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U, V, hU, _, hp, hk, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hp (mem_singleton p))] with q hq
  exact fun y hy => interior_subset (s := {t : P × X | Q t.1 t.2}) (hUV (show (q, y) ∈ U ×ˢ V from ⟨hq, hk hy⟩))

/-- In a neighborhood of the original diffeomorphism, a compact set
remains covered. The witnesses may depend on both parameter and target. -/
private theorem eventually_covered [CompleteSpace X]
    (hF : StateC1 F) {H : X ≃ₜ X} (hH : ContDiff ℝ 1 H.symm)
    (hp : F p = H) {K : Set X} (hK : IsCompact K) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ K, y ∈ range (F q) := by
  let T : P × X → X → X := fun t x => x - H.symm (F t.1 x) + H.symm t.2
  have hT : StateC1 T := by
    have hin : StateC1 (fun t : P × X => F t.1) :=
      ⟨hF.joint.comp (continuous_fst.fst.prodMk continuous_snd), fun t => hF.diff t.1,
        hF.deriv.comp (continuous_fst.fst.prodMk continuous_snd)⟩
    have hout : StateC1 (fun _ : P × X => (H.symm : X → X)) :=
      ⟨H.symm.continuous.comp continuous_snd, fun _ => hH.differentiable one_ne_zero,
        (contDiff_one_iff_fderiv.mp hH).2.comp continuous_snd⟩
    have hg := hout.comp hin
    exact StateC1.of_derivatives
      ((continuous_snd.sub hg.joint).add (H.symm.continuous.comp continuous_fst.snd))
      _ (continuous_const.sub hg.deriv)
      (fun t x => ((hasFDerivAt_id (𝕜 := ℝ) x).sub
        (hg.diff t x).hasFDerivAt).add_const _)
  apply compact_eventually hK
  intro y _
  have he : T (p, y) = const X (H.symm y) := by
    funext x
    simp [T, hp]
  obtain ⟨w, _, _, _, hw⟩ := hT.continue_fixed
    (p := (p, y)) (z := H.symm y) (by rw [he]; rfl) (by rw [he, fderiv_const]; simp)
  filter_upwards [hw] with t ht
  refine ⟨w t, H.symm.injective ?_⟩
  have heq : w t - H.symm (F t.1 (w t)) + H.symm t.2 = w t := ht.1
  calc
    H.symm (F t.1 (w t)) = w t - (w t - H.symm (F t.1 (w t))) := by abel
    _ = H.symm t.2 := by rw [eq_sub_of_add_eq heq]; abel

/-- Compare the parameter maps to a fixed diffeomorphism in its own
coordinates. The displacement has small derivative throughout the ball. -/
private theorem eventually_injective [ProperSpace X]
    (hF : StateC1 F) {H : X ≃ₜ X} (hH : ContDiff ℝ 1 H.symm)
    (hp : F p = H) (R : ℝ) :
    ∀ᶠ q in 𝓝 p, InjOn (F q) (closedBall 0 R) ∧
      ∀ x ∈ closedBall 0 R, Injective (fderiv ℝ (F q) x) := by
  let D : P → X → X := fun q x => x - H.symm (F q x)
  have hout : StateC1 (fun _ : P => (H.symm : X → X)) :=
    ⟨H.symm.continuous.comp continuous_snd, fun _ => hH.differentiable one_ne_zero,
      (contDiff_one_iff_fderiv.mp hH).2.comp continuous_snd⟩
  have hg := hout.comp hF
  have hd (q : P) (x : X) := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hg.diff q x).hasFDerivAt
  have hD : StateC1 D := StateC1.of_derivatives (continuous_snd.sub hg.joint)
    _ (continuous_const.sub hg.deriv) hd
  have he : D p = const X 0 := by
    funext x
    simp [D, hp]
  have hsmall : ∀ᶠ q in 𝓝 p, ∀ x ∈ closedBall 0 R, ‖fderiv ℝ (D q) x‖ < 1/2 := by
    apply compact_eventually (isCompact_closedBall _ _)
    intro x _
    exact (isOpen_lt hD.deriv.norm continuous_const).eventually_mem
      (by change ‖fderiv ℝ (D p) x‖ < 1 / 2; rw [he, fderiv_const]; simp)
  filter_upwards [hsmall] with q hq
  constructor
  · intro x hx y hy heq
    have hle := (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hD.diff q z) (fun z hz => (hq z hz).le) hy hx
    have : D q x - D q y = x - y := by simp [D, heq]
    rw [this] at hle
    by_contra hne
    exact hle.not_gt (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num))
  · intro x hx
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have heq : fderiv ℝ (D q) x v = v := by
      change fderiv ℝ (id - H.symm ∘ F q) x v = v
      rw [(hd q x).fderiv, fderiv_comp x (hout.diff q _) (hF.diff q _)]
      simp [hv]
    by_contra hne
    have hlt := ((fderiv ℝ (D q) x).le_opNorm v).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) ((hq x hx).trans (by norm_num)))
    rw [heq] at hlt
    exact lt_irrefl _ hlt

variable [FiniteDimensional ℝ X]

private theorem complete_limits : IsCompletelyMetrizableSpace (Limits r X) := by
  haveI : IsCompletelyMetrizableSpace (JetSpace r X) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := JetSpace r X)
  exact isClosed_closure.isCompletelyMetrizableSpace

private def good (n : ℕ) : Set (Limits r X) := {J |
  InjOn (eval J) (closedBall 0 n) ∧
  (∀ x ∈ closedBall 0 (n : ℝ), Injective (fderiv ℝ (eval J) x)) ∧
  ∀ y ∈ closedBall 0 (n : ℝ), y ∈ range (eval J)}

private theorem mem_interior_good (hr : 1 ≤ r) (f : CrDiffeo r X) (n : ℕ) :
    embed f ∈ interior (good n) := by
  letI := FiniteDimensional.complete ℝ X
  have hs := stateC1_eval (X := X) hr
  have hi : ContDiff ℝ 1 f.homeo.symm := f.inverse_regular.of_le (by
    simpa using (Nat.cast_le (α := WithTop ℕ∞)).mpr hr)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_injective hs hi (eval_embed f) n,
    eventually_covered hs hi (eval_embed f) (isCompact_closedBall 0 (n : ℝ))] with J hJ hcov
  exact ⟨hJ.1, hJ.2, hcov⟩

private theorem range_of_good (hr : 1 ≤ r) (J : Limits r X) (h : ∀ n, J ∈ good n) :
    J ∈ range embed := by
  letI := FiniteDimensional.complete ℝ X
  have hn (x : X) : ∃ n : ℕ, x ∈ closedBall 0 (n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
    exact ⟨n, mem_closedBall.mpr hn.le⟩
  have hbij : Bijective (eval J) := by
    constructor
    · intro x y hxy
      obtain ⟨a, ha⟩ := hn x
      obtain ⟨b, hb⟩ := hn y
      exact (h (max a b)).1 (closedBall_subset_closedBall
        (Nat.cast_le.mpr (le_max_left _ _)) ha) (closedBall_subset_closedBall
        (Nat.cast_le.mpr (le_max_right _ _)) hb) hxy
    · intro y
      obtain ⟨n, hy⟩ := hn y
      exact (h n).2.2 y hy
  have hlin (x : X) : ∃ A : X ≃L[ℝ] X,
      fderiv ℝ (eval J) x = (A : X →L[ℝ] X) := by
    obtain ⟨n, hx⟩ := hn x
    let L := fderiv ℝ (eval J) x
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap
      ((h n).2.1 x hx)).toContinuousLinearEquiv, rfl⟩
  choose A hA using hlin
  have hs (x : X) : HasStrictFDerivAt (eval J) (A x : X →L[ℝ] X) x := by
    rw [← hA]
    exact (regular_eval J).contDiffAt.hasStrictFDerivAt (by simpa using Nat.ne_of_gt hr)
  have hopen : IsOpenMap (eval J) :=
    isOpenMap_iff_nhds_le.mpr fun x => (hs x).map_nhds_eq_of_equiv.ge
  let H := (Equiv.ofBijective (eval J) hbij).toHomeomorphOfContinuousOpen
    (regular_eval J).continuous hopen
  let f : CrDiffeo r X := ⟨H, regular_eval J, H.contDiff_symm
    (f₀' := A) (fun x => (hs x).hasFDerivAt) (regular_eval J)⟩
  refine ⟨f, Subtype.ext ?_⟩
  funext i
  exact ContinuousMap.ext (congrFun (jet_eq J i i.property))

/-- The diffeomorphism jets are a dense Gδ in their closure. -/
theorem isGδ_range_embed (hr : 1 ≤ r) : IsGδ (range (embed (r := r) (X := X))) := by
  apply isGδ_iff_eq_iInter_nat.mpr
  refine ⟨fun n => interior (good n), fun _ => isOpen_interior, ?_⟩
  ext J
  rw [mem_iInter]
  constructor
  · rintro ⟨f, rfl⟩ n
    exact mem_interior_good hr f n
  · exact fun h => range_of_good hr J (fun n => interior_subset (h n))

/-- The actual forward compact-open Cʳ topology on diffeomorphisms of
a finite-dimensional real normed vector space is Baire whenever r ≥ 1. -/
theorem baireSpace (hr : 1 ≤ r) : BaireSpace (CrDiffeo r X) := by
  haveI : IsCompletelyMetrizableSpace (Limits r X) := complete_limits
  haveI : BaireSpace (range (embed (r := r) (X := X))) :=
    (isGδ_range_embed hr).baireSpace_of_dense denseRange_embed
  exact embedding_embed.toHomeomorph.symm.baireSpace

end Newhouse.CrDiffeo

