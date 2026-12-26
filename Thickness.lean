import NewhouseGap
import Mathlib.Data.Set.Card

/-!
# Classical presentation thickness and the numerical gap lemma

A gap presentation assigns distinct natural indices, allowing unused
indices for finite presentations. Earlier gaps and the hull endpoints
bound the two bridges of the current gap. The supremum is taken over
all presentations and all nonnegative lower bounds for both bridge
ratios. A real-valued thickness is used only in the presence of a gap.
-/

noncomputable section
namespace NewhouseGap
open Set Function
variable {K : Frame}

/-- Sort gaps by descending width, breaking ties from left to right. -/
def Earlier (g h : Gap K) : Prop :=
  h.width < g.width ∨ h.width = g.width ∧ g.left < h.left

theorem Earlier.trans {g h j : Gap K} (a : Earlier g h) (b : Earlier h j) : Earlier g j := by
  unfold Earlier at *
  rcases a with a | ⟨a,a'⟩ <;> rcases b with b | ⟨b,b'⟩
  · exact Or.inl (b.trans a)
  · exact Or.inl (b.trans_lt a)
  · exact Or.inl (b.trans_eq a)
  · exact Or.inr ⟨b.trans a,a'.trans b'⟩

theorem Earlier.total {g h : Gap K} (hne : g ≠ h) : Earlier g h ∨ Earlier h g := by
  rcases lt_trichotomy g.width h.width with hw | hw | hw
  · exact Or.inr (Or.inl hw)
  · rcases gap_order g h hne with hl | hr
    · exact Or.inl (Or.inr ⟨hw.symm,g.lt.trans_le hl⟩)
    · exact Or.inr (Or.inr ⟨hw,h.lt.trans_le hr⟩)
  · exact Or.inl (Or.inl hw)

theorem earlier_finite (g : Gap K) : {j | Earlier j g}.Finite := by
  have h : {j : Gap K | g.width ≤ j.width}.Finite :=
    finite_large_gaps K g.width g.width_pos
  exact h.subset fun _ hj => hj.elim (fun he => he.le) (fun he => he.1.le)

def gapRank (g : Gap K) : ℕ := {j | Earlier j g}.ncard

theorem Earlier.rank_lt {g h : Gap K} (he : Earlier g h) : gapRank g < gapRank h := by
  apply Set.ncard_lt_ncard _ (earlier_finite h)
  refine ⟨fun _ hj => Earlier.trans hj he,?_⟩
  intro hsub
  have hbad : Earlier g g := hsub he
  simp [Earlier] at hbad

theorem gapRank_injective : Injective (gapRank (K := K)) := by
  intro g h eq
  by_contra hne
  exact (Earlier.total hne).elim (fun a => a.rank_lt.ne eq) (fun a => a.rank_lt.ne eq.symm)

theorem width_of_rank_lt {g h : Gap K} (hr : gapRank h < gapRank g) : g.width ≤ h.width := by
  by_contra! hlt
  exact hr.not_ge (Earlier.rank_lt (Or.inl hlt : Earlier g h)).le

/-- The adjacent component on either side must have length at least
s times the width of the gap just removed. Testing every earlier gap
is equivalent to testing the nearest earlier endpoint on that side. -/
def PresentationBound (rank : Gap K → ℕ) (s : ℝ) : Prop :=
  (∀ g : Gap K, s * g.width ≤ g.left - K.lo ∧ s * g.width ≤ K.hi - g.right) ∧
  (∀ g h, rank h < rank g →
    (g.right ≤ h.left → s * g.width ≤ h.left - g.right) ∧
    (h.right ≤ g.left → s * g.width ≤ g.left - h.right))

theorem sorted_bound {s : ℝ} (h : Thick K s) : PresentationBound (K := K) gapRank s :=
  ⟨h.1,fun g j hj => h.2 g j (width_of_rank_lt hj)⟩

/-- Moving a shorter gap ahead of a longer one cannot improve the
global lower bound. In particular no genericity of gap lengths is needed. -/
theorem thick_of_order {rank : Gap K → ℕ} (hi : Injective rank) {s : ℝ}
    (hs : 0 ≤ s) (h : PresentationBound rank s) : Thick K s := by
  refine ⟨h.1,?_⟩
  intro g j hw
  rcases lt_trichotomy (rank j) (rank g) with hr | hr | hr
  · exact h.2 g j hr
  · have e := hi hr
    subst j
    exact ⟨fun a => (g.lt.not_ge a).elim,fun a => (g.lt.not_ge a).elim⟩
  · have le := mul_le_mul_of_nonneg_left hw hs
    exact ⟨fun a => le.trans ((h.2 j g hr).2 a),fun a => le.trans ((h.2 j g hr).1 a)⟩

def admissible (K : Frame) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ rank : Gap K → ℕ, Injective rank ∧ PresentationBound rank s}

theorem admissible_iff {s : ℝ} : s ∈ admissible K ↔ 0 ≤ s ∧ Thick K s := by
  constructor
  · rintro ⟨hs,_,hi,hb⟩
    exact ⟨hs,thick_of_order hi hs hb⟩
  · rintro ⟨hs,h⟩
    exact ⟨hs,gapRank,gapRank_injective,sorted_bound h⟩

theorem zero_admissible (K : Frame) : 0 ∈ admissible K := by
  refine admissible_iff.mpr ⟨le_rfl,?_,?_⟩
  · intro g
    rw [zero_mul]
    exact ⟨sub_nonneg.mpr (K.bounded g.left_mem).1,sub_nonneg.mpr (K.bounded g.right_mem).2⟩
  · intro g j _
    rw [zero_mul]
    exact ⟨fun he => sub_nonneg.mpr he,fun he => sub_nonneg.mpr he⟩

/-- Numerical thickness on the domain of compact sets with a bounded
complementary gap. Gap-free hulls can use Thick at every finite level. -/
def thickness (K : Frame) (_ : Nonempty (Gap K)) : ℝ := sSup (admissible K)

theorem numerical_bound (hK : Nonempty (Gap K)) : Thick K (thickness K hK) := by
  have hle (g : Gap K) (b : ℝ) (hh : ∀ t, Thick K t → t*g.width ≤ b) :
      thickness K hK * g.width ≤ b := by
    apply (le_div_iff₀ g.width_pos).mp
    exact csSup_le ⟨0,zero_admissible K⟩ fun t ht =>
      (le_div_iff₀ g.width_pos).mpr (hh t (admissible_iff.mp ht).2)
  constructor
  · intro g
    exact ⟨hle g _ fun _ h => (h.1 g).1,hle g _ fun _ h => (h.1 g).2⟩
  · intro g j hw
    exact ⟨fun he => hle g _ fun _ h => (h.2 g j hw).1 he,
      fun he => hle g _ fun _ h => (h.2 g j hw).2 he⟩

theorem thickness_greatest (hK : Nonempty (Gap K)) :
    IsGreatest (admissible K) (thickness K hK) := by
  obtain ⟨g⟩ := hK
  have hb : BddAbove (admissible K) := by
    refine ⟨(g.left-K.lo)/g.width,?_⟩
    intro t ht
    exact (le_div_iff₀ g.width_pos).mpr (((admissible_iff.mp ht).2.1 g).1)
  exact ⟨admissible_iff.mpr ⟨le_csSup hb (zero_admissible K),numerical_bound ⟨g⟩⟩,
    fun _ h => le_csSup hb h⟩

theorem numerical_gap (A B : Frame) (hA : Nonempty (Gap A)) (hB : Nonempty (Gap B))
    (hprod : 1 ≤ thickness A hA * thickness B hB)
    (hleft : A.lo ≤ B.hi) (hright : B.lo ≤ A.hi)
    (hAB : NoGapContainment A B) (hBA : NoGapContainment B A) :
    (A.carrier ∩ B.carrier).Nonempty := by
  have ha : 0 ≤ thickness A hA := (thickness_greatest hA).2 (zero_admissible A)
  have hb : 0 ≤ thickness B hB := (thickness_greatest hB).2 (zero_admissible B)
  have hp : 0 < thickness A hA * thickness B hB := zero_lt_one.trans_le hprod
  exact newhouse_gap_closed_hulls_ge A B _ _ (pos_of_mul_pos_left hp hb)
    (pos_of_mul_pos_right hp ha) hprod
    (bridges_of_thick A _ (numerical_bound hA)) (bridges_of_thick B _ (numerical_bound hB))
    hleft hright hAB hBA
end NewhouseGap
