import SurvivorLeaves
import HolonomyThickness
import Thickness

/-!
# Contacts of two translated stable transversals in the induced model

Here the parameter is vertical translation in a scalar section. Contacts
of graph levels concern this model alone. Identification with homoclinic
tangencies of a smooth dynamical family requires further geometry.
-/

open Set Filter Topology

noncomputable section
namespace NearCriticalHorseshoe
open TentSurvivor NewhouseGap

/-- The point of the padded interval corresponding to the left survivor. -/
def referenceBase (N : ℕ) [Fact (1 ≤ N)] : J N :=
  ⟨a N, by
    have hN : 1 ≤ N := Fact.out
    have hp := padding_pos N hN
    have h := ((K_step N).mp (a_mem N hN)).1.2
    exact ⟨by linarith,by linarith⟩⟩

/-- A concrete induced model. The stable coordinate contracts to the
left survivor, and each angular error is constant on its strip. -/
def constantModel (N : ℕ) [Fact (1 ≤ N)] (e : Symbol N → ℝ)
    (he : ∀ j, |e j| ≤ padding N / 2) : Model N (J N) where
  stable := fun _ _ => referenceBase N
  error := fun j _ => e j
  stableLip := by
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  errorLip := by
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  errorSmall := fun j _ => he j
  D := (b N + padding N) - (a N - padding N)
  Dnonneg := sub_nonneg.mpr ((referenceBase N).property.1.trans (referenceBase N).property.2)
  diam := by
    intro p q
    have hh (x y : J N) : dist x y ≤ (b N + padding N) - (a N - padding N) := by
      change dist x.val y.val ≤ _
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [x.property.1,y.property.2],by linarith [x.property.2,y.property.1]⟩
    rw [Prod.dist_eq]
    exact max_le (hh _ _) (hh _ _)

def referenceModel (N : ℕ) [Fact (1 ≤ N)] : Model N (J N) :=
  constantModel N (fun _ => 0) (by
    intro j
    rw [abs_zero]
    exact half_pos (padding_pos N Fact.out) |>.le)

theorem reference_thickness (N : ℕ) [Fact (1 ≤ N)] :
    ∃ F : Frame, F.carrier = (referenceModel N).sectionSet (referenceBase N) ∧
      ∀ T, Thick F T ↔ T ≤ (2:ℝ)^N - 1 :=
  (referenceModel N).exact_section_thickness _ (fun _ _ => rfl)

/-- Numerical Newhouse thickness, defined via the supremum over gap
presentations, for the very same transversal as the model. -/
theorem reference_numerical_thickness (N : ℕ) [Fact (1 ≤ N)] :
    ∃ (F : Frame) (hg : Nonempty (Gap F)),
      F.carrier = (referenceModel N).sectionSet (referenceBase N) ∧
      thickness F hg = (2:ℝ)^N-1 := by
  have hN : 1 ≤ N := Fact.out
  let F := frame N hN
  have hg : Nonempty (Gap F) := ⟨leftmostGap N hN⟩
  refine ⟨F,hg,((referenceModel N).exact_section _ (fun _ _ => rfl)).symm,?_⟩
  apply le_antisymm
  · exact tent_thickness_optimal N hN _ (numerical_bound hg)
  · exact (thickness_greatest hg).2 (admissible_iff.mpr
      ⟨by linarith [pow_ge_two N hN],tent_thickness N hN⟩)

theorem tent_differences (N : ℕ) [Fact (1 ≤ N)] :
    {d | ∃ x ∈ K N, ∃ y ∈ K N, x - y = d} = Icc (a N - b N) (b N - a N) := by
  have hN : 1 ≤ N := Fact.out
  have h : Thick (frame N hN) 1 :=
    (exact_tent_thickness N hN 1).mpr (by unfold tau; linarith [pow_ge_two N hN])
  exact HolonomyThickness.self_difference (frame N hN) h

namespace Model
variable {N : ℕ} [Fact (1 ≤ N)] {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
variable (M : Model N A)

def contacts (x y : A) : Set ℝ :=
  {d | ∃ s t, M.level x s - M.level y t = d}

/-- In the zero-angular-error model the translation parameter set is a
closed interval. No condition on the stable dynamics beyond the model
bounds is needed. -/
theorem contacts_exact (x y : A) (he : ∀ j p, M.error j p = 0) :
    M.contacts x y = Icc (a N - b N) (b N - a N) := by
  rw [← tent_differences N]
  ext d
  constructor
  · rintro ⟨s,t,rfl⟩
    exact ⟨M.level x s, M.exact_section x he ▸ (show M.level x s ∈ M.sectionSet x from ⟨s,rfl⟩),
      M.level y t, M.exact_section y he ▸ (show M.level y t ∈ M.sectionSet y from ⟨t,rfl⟩),rfl⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [← M.exact_section x he] at hu
    rw [← M.exact_section y he] at hv
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    exact ⟨s,t,rfl⟩

/-- A two-sided bound when the uncoupled angular map is perturbed.
It bounds the distance to the set of contacts, without claiming that the
perturbed set of translations contains an interval. -/
theorem contacts_bounds (x y : A) (ε : ℝ) (he : ∀ j p, |M.error j p| ≤ ε) :
    (∀ d ∈ M.contacts x y, ∃ e ∈ Icc (a N - b N) (b N - a N), |d-e| ≤ 2*ε) ∧
    (∀ e ∈ Icc (a N - b N) (b N - a N), ∃ d ∈ M.contacts x y, |d-e| ≤ 2*ε) := by
  have hdiff {u v r t : ℝ} (h : |u-r| ≤ ε) (g : |v-t| ≤ ε) :
      |u-v-(r-t)| ≤ 2*ε := by
    rw [show u-v-(r-t) = (u-r)-(v-t) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [← tent_differences N]
  constructor
  · rintro _ ⟨s,t,rfl⟩
    obtain ⟨u,hu,h₁⟩ := M.section_to_survivor x s ε he
    obtain ⟨v,hv,h₂⟩ := M.section_to_survivor y t ε he
    exact ⟨u-v,⟨u,hu,v,hv,rfl⟩,hdiff h₁ h₂⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨s,h₁⟩ := M.survivor_to_section x ε he hu
    obtain ⟨t,h₂⟩ := M.survivor_to_section y ε he hv
    exact ⟨_,⟨s,t,rfl⟩,hdiff h₁ h₂⟩

/-- Restrict the two symbols at infinity to any prescribed constants.
The corresponding contact parameters are still dense. -/
def tailContacts (x y : A) (j k : Symbol N) : Set ℝ :=
  {d | ∃ s t : ℕ → Symbol N, (∀ᶠ i in atTop, s i = j) ∧
    (∀ᶠ i in atTop, t i = k) ∧ M.level x s - M.level y t = d}

private def cap (s : ℕ → Symbol N) (j : Symbol N) (n i : ℕ) : Symbol N :=
  if i < n then s i else j

private theorem cap_limit (s : ℕ → Symbol N) (j : Symbol N) : Tendsto (cap s j) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop i] with n hn
  exact if_pos hn

private theorem cap_tail (s : ℕ → Symbol N) (j : Symbol N) (n : ℕ) :
    ∀ᶠ i in atTop, cap s j n i = j := by
  filter_upwards [eventually_ge_atTop n] with i hi
  exact if_neg hi.not_gt

theorem contacts_tail_dense (x y : A) (j k : Symbol N) :
    M.contacts x y ⊆ closure (M.tailContacts x y j k) := by
  rintro _ ⟨s,t,rfl⟩
  have h₁ := (M.level_continuous x).continuousAt.tendsto.comp (cap_limit s j)
  have h₂ := (M.level_continuous y).continuousAt.tendsto.comp (cap_limit t k)
  exact mem_closure_of_tendsto (h₁.sub h₂) (Eventually.of_forall
    fun n => ⟨_,_,cap_tail s j n,cap_tail t k n,rfl⟩)

theorem closure_tailContacts (x y : A) (j k : Symbol N) (he : ∀ i p, M.error i p = 0) :
    closure (M.tailContacts x y j k) = Icc (a N - b N) (b N - a N) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rw [← M.contacts_exact x y he]
    rintro _ ⟨s,t,_,_,rfl⟩
    exact ⟨s,t,rfl⟩
  · rw [← M.contacts_exact x y he]
    exact M.contacts_tail_dense x y j k

end Model
end NearCriticalHorseshoe


