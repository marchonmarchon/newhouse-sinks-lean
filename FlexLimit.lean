import FlexRun
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! Bounded tangent directions are unique. This gives differentiability of
the infinite leaves and convergence of the directions on finite passes. -/
namespace Path
def Bounded (R : Path) (t : ℝ) := ∀ i, ‖R.run (1,t) i‖ ≤ 1

theorem unique {R : Path} {s t : ℝ} (hs : R.Bounded s) (ht : R.Bounded t) : s = t := by
  have hab (n : ℕ) : |s-t| * 2^n ≤ 2 := by
    let z : Plane := ((1,s) : Plane) - (1,t)
    have hz : (R.run z 0).1 = 0 := sub_self _
    have he := R.track (z := R.run z) (n := n) (fun _ _ => rfl) hz
    have hu : ‖R.run z n‖ ≤ 2 := by
      unfold z
      rw [R.sub_run]
      linarith [norm_sub_le (R.run (1,s) n) (R.run (1,t) n),hs n,ht n]
    rw [he, norm_smul,vec,norm_smul,norm_axis (R.unit n),mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (R.pos n)] at hu
    exact (mul_le_mul_of_nonneg_left (R.growth n).1 (abs_nonneg (s-t))).trans hu
  by_contra h
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn⟩ := (hp.eventually (eventually_gt_atTop (2/|s-t|))).exists
  have hd := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hn
  linarith [hab n]

theorem converges {α : Type*} {l : Filter α} [l.NeBot] {R : Path}
    {Q : α → Path} {u : α → ℝ}
    (hc : ∀ i, Tendsto (fun n => (Q n).A i) l (𝓝 (R.A i)))
    (hb : ∀ i, ∀ᶠ n in l, ‖(Q n).run (1,u n) i‖ ≤ 1) :
    ∃ t : ℝ, Tendsto u l (𝓝 t) ∧ R.Bounded t := by
  have one (g : Ultrafilter α) (hg : (g : Filter α) ≤ l) :
      ∃ t : ℝ, Tendsto u (g : Filter α) (𝓝 t) ∧ R.Bounded t := by
    have he : Icc (-1:ℝ) 1 ∈ g.map u := by
      change ∀ᶠ n in (g : Filter α), u n ∈ Icc (-1:ℝ) 1
      filter_upwards [(hb 0).filter_mono hg] with n hn
      exact abs_le.mp ((norm_snd_le ((1,u n) : Plane)).trans hn)
    obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (g.map u) he
    have hu : Tendsto u (g : Filter α) (𝓝 t) := ht
    have hrun (i : ℕ) : Tendsto (fun n => (Q n).run (1,u n) i)
        (g : Filter α) (𝓝 (R.run (1,t) i)) := by
      induction i with
      | zero => exact tendsto_const_nhds.prodMk_nhds hu
      | succ i ih =>
        have h : Continuous (fun z : Op × Plane => z.1 z.2) :=
          continuous_fst.clm_apply continuous_snd
        exact (h.tendsto _).comp (((hc i).mono_left hg).prodMk_nhds ih)
    exact ⟨t,hu,fun i => le_of_tendsto (hrun i).norm ((hb i).filter_mono hg)⟩
  obtain ⟨t,_,hb'⟩ := one (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨t,(tendsto_iff_ultrafilter _ _ _).mpr ?_,hb'⟩
  intro g hg
  obtain ⟨v,hv,hb''⟩ := one g hg
  rwa [unique hb' hb'']
end Path

end LinkedHorseshoe.Flex
