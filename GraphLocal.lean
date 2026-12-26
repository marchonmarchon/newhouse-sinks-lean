import GraphCore
import DilationIsotopy

/-!
# Compactly realizing a strongly contracting extension

The product of a planar core and a transverse homothety can be realized
on any compact set. First deform the identity through positive diagonal
maps. The remaining factor has the identity germ at the origin, so it
can be localized by dilation.
-/

noncomputable section
open Set Filter Topology QuadraticBirth Newhouse Function Metric Newhouse.Localization
open scoped ContDiff
namespace LinkedHorseshoe.Flex

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace ProductMotion
abbrev D := QuadraticBirth.diagonal (1/3) (5/2)
abbrev T := QuadraticBirth.diagonal 3 (2/5)
private def a (t : ℝ) := 1/3 + 2/3*(1-t)^2
private def b (t : ℝ) := 1 + 3/2*t^2
private def c (δ t : ℝ) := δ + (1-δ)*(1-t)^2
private def path (δ t : ℝ) (x : Plane × Y) : Plane × Y :=
  (QuadraticBirth.diagonal (a t) (b t) x.1, c δ t • x.2)

private theorem smooth_path (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Plane × Y) => path δ p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × (Plane × Y) =>
    ((a p.1 * p.2.1.1,b p.1 * p.2.1.2), c δ p.1 • p.2.2))
  unfold a b c
  fun_prop

private theorem path_inv {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (t : ℝ) :
    ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (path (Y := Y) δ t) ∧
      RightInverse g (path δ t) := by
  have ha : a t ≠ 0 := by unfold a; positivity
  have hb : b t ≠ 0 := by unfold b; positivity
  have hc : c δ t ≠ 0 := by
    unfold c
    exact (add_pos_of_pos_of_nonneg hδ (mul_nonneg (sub_nonneg.mpr hδ') (sq_nonneg _))).ne'
  let g := fun x : Plane × Y =>
    (QuadraticBirth.diagonal (a t)⁻¹ (b t)⁻¹ x.1,(c δ t)⁻¹ • x.2)
  refine ⟨g,?_,?_,?_⟩
  · exact ((QuadraticBirth.diagonal (a t)⁻¹ (b t)⁻¹).contDiff.comp contDiff_fst).prodMk
      (contDiff_const.smul contDiff_snd)
  · intro z
    ext <;> simp [path,g,QuadraticBirth.diagonal,ha,hb,hc]
  · intro z
    ext <;> simp [path,g,QuadraticBirth.diagonal,ha,hb,hc]

theorem undo (x : Plane) : T (D x) = x := by
  ext <;> simp [D,T,QuadraticBirth.diagonal]; ring

theorem redo (x : Plane) : D (T x) = x := by
  ext <;> simp [D,T,QuadraticBirth.diagonal]; ring

variable [FiniteDimensional ℝ Y]
variable {K : Set (Plane × Y)}

theorem linear_join {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : IsCompact K) :
    Join K id (fun x => (D x.1,δ • x.2)) := by
  have h := Localization.join hK (smooth_path δ) (path_inv hδ hδ') 0 1
  have h₀ : path (Y := Y) δ 0 = id := by
    funext z
    ext <;> norm_num [path,QuadraticBirth.diagonal,a,b,c]
  have h₁ : path (Y := Y) δ 1 = fun x => (D x.1,δ • x.2) := by
    funext z
    norm_num [path,a,b,c,D]
  rwa [h₀,h₁] at h

end ProductMotion

namespace Core
open ProductMotion
variable {A : CrDiffeo 2 Plane} {L δ : ℝ}

/-- The planar core agrees with the linear saddle near the origin. -/
theorem origin (hA : Core A L) : (⇑A) =ᶠ[𝓝 0] (⇑D) := by
  have h : (0 : Plane) ∈ slab false := by
    constructor <;> constructor <;> norm_num [foot]
  have he : (⇑A) =ᶠ[𝓝 0] (⇑(base 2)) := by
    filter_upwards [closedBall_mem_nhds (0 : Plane) (by norm_num : (0:ℝ) < 3)] with x hx
    exact hA.agrees hx
  filter_upwards [he,slab_germ 2 false h] with z hz hz'
  rw [hz,hz']
  ext <;> simp [stripModel,side,foot,D,QuadraticBirth.diagonal]

variable [FiniteDimensional ℝ Y] {K : Set (Plane × Y)}

private theorem shear_join (hA : Core A L) (hk : IsCompact K) :
    Join K id (fun p => (A (T p.1),p.2)) := by
  let g := fun p : Plane × Y => (D (A.homeo.symm p.1),p.2)
  refine realize_germ (g := g) hk ?_ ?_ ?_ ?_ ?_
  · exact (hA.smooth.comp (T.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  · have ht : Tendsto (fun p : Plane × Y => T p.1) (𝓝 0) (𝓝 0) := by
      simpa using (T.continuous.comp continuous_fst).tendsto (0 : Plane × Y)
    filter_upwards [ht.eventually hA.origin] with p hp
    exact Prod.ext (hp.trans (redo p.1)) rfl
  · exact (D.contDiff.comp (hA.backward.comp contDiff_fst)).prodMk contDiff_snd
  · intro p
    simp [g,redo]
  · intro p
    simp [g,undo]

/-- Compact localization of the product map on an arbitrary compact set.
The support is contained in a ball, with no prescribed bound on its radius. -/
theorem join_product (hA : Core A L) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : IsCompact K) :
    Newhouse.Localization.Join K id (fun p : Plane × Y => (A p.1,δ • p.2)) := by
  let B := fun p : Plane × Y => (D p.1,δ • p.2)
  have hB : Continuous B :=
    (D.continuous.comp continuous_fst).prodMk (continuous_const.smul continuous_snd)
  obtain ⟨H,R,hR,hH,hI,hfix,he⟩ := hA.shear_join (hk.image hB)
  apply (linear_join hδ hδ' hk).trans
  refine ⟨H,R,hR,hH,hI,hfix,?_⟩
  intro p hp
  simpa only [id_eq,B,undo] using he (B p) (mem_image_of_mem B hp)

end Core
end LinkedHorseshoe.Flex
