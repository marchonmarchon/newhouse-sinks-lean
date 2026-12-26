import LinkedLoops

/-!
# Independent endpoint control and derivative profile of long strip words

The beginning and end of a word specify the two limiting coordinates.
The first coordinate is read in reverse order. Uniform cylinder bounds
give convergence even when the two endpoints have unrelated addresses.
-/

noncomputable section
namespace LinkedHorseshoe
open Newhouse QuadraticBirth Set Function Filter Topology BoundedDistortion DynamicalCantor
  DynamicalContacts

private theorem word_choice {S : System} {x a : ℝ} (hx : x ∈ K S) (ha : a ∈ J)
    (n : ℕ) : ∃ w : List Bool, w.length = n ∧ ∀ u : List Bool,
      dist (S.toBranches.word (w ++ u) a) x ≤ S.toBranches.ρ ^ n := by
  obtain ⟨p,hp,hxp⟩ := (S.presentation.mem_stage n x).mp (mem_iInter.mp hx n)
  obtain ⟨w,hw,rfl⟩ := (S.mem_level n p).mp hp
  refine ⟨w,hw,?_⟩
  intro u
  have hh := S.cyl_nested w u (S.word_in_cylinder _ (inside ha))
  rw [← hw,Real.dist_eq]
  refine le_trans ?_ (S.width_bound w)
  change |S.toBranches.word (w ++ u) a - x| ≤ (S.cyl w).2 - (S.cyl w).1
  exact abs_sub_le_iff.mpr ⟨sub_le_sub hh.2 hxp.1,sub_le_sub hxp.2 hh.1⟩

/-- A single strip word of every length converges to both prescribed
endpoints at once. -/
theorem create_words {x y : ℝ} (hx : x ∈ K thirds) (hy : y ∈ K fifths) {a v : ℝ}
    (ha : a ∈ J) (hv : v ∈ J) :
    ∃ w : ℕ → List Bool, (∀ n, (w n).length = n) ∧
      Tendsto (fun n => thirds.toBranches.word (w n).reverse a) atTop (𝓝 x) ∧
      Tendsto (fun n => fifths.toBranches.word (w n) v) atTop (𝓝 y) := by
  choose s hs hs' using word_choice hx ha
  choose t ht ht' using word_choice hy hv
  let w := fun n : ℕ => t (n-n/2) ++ (s (n/2)).reverse
  have h₁ : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (2*m)).mono fun n hn => by omega
  have h₂ : Tendsto (fun n : ℕ => n-n/2) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) h₁
  refine ⟨w,?_,?_,?_⟩
  · intro n
    simp only [w,List.length_append,List.length_reverse,hs,ht]
    omega
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one thirds.toBranches.ρ_pos.le
        thirds.toBranches.ρ_lt).comp h₁)
    intro n
    simp only [w,List.reverse_append,List.reverse_reverse]
    exact hs' _ _
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => ht' _ _)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one fifths.toBranches.ρ_pos.le
        fifths.toBranches.ρ_lt).comp h₂)

/-- For the strip derivative, the two limiting directions are exact
at every length. The mixed error decays at rate 5/6. -/
def strip_profile : RankProfile linear (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) where
  P n := (1/3 : ℝ)^n • QuadraticBirth.diagonal 1 0
  t n := (5/2 : ℝ)^n
  cov _ := ContinuousLinearMap.snd ℝ ℝ ℝ
  dir _ := (0,1)
  small := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/3 by norm_num)
      (by norm_num)
    simpa using ht.smul_const (QuadraticBirth.diagonal 1 0)
  mixed := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ (5/2)*(1/3) by norm_num)
      (by norm_num)
    simp only [smul_smul,← mul_pow]
    simpa using ht.smul_const (QuadraticBirth.diagonal 1 0)
  first := tendsto_const_nhds
  last := tendsto_const_nhds
  decomp := by
    exact Eventually.of_forall fun n z => by
      ext <;> simp [linear,QuadraticBirth.diagonal]

end LinkedHorseshoe

