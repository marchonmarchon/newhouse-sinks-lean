import BaseDiffeo
import ProductLift
import LayerParameters
import JointRegularity
import ReturnUnfolding
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Unconditional smooth coexistence in a particular family on real three-space

Each attracting invariant plane has a copy of the quadratic unfolding,
with a different prescribed splitting center. The centers form a dense
sequence. Smoothness across the accumulation plane follows from the
estimates on all derivatives of the two scalar controls. Openness follows
from continuation of the lifted sinks, and density from actual orbits
of the explicit planar model. This construction does not produce an
open set in the space of all diffeomorphisms.
-/

noncomputable section
open Set Metric Filter Topology ClassicalNewhouse1996 Newhouse
open scoped ContDiff
namespace QuadraticBirth.Layers

abbrev Space := ℝ × Plane

def skew (G : ℝ → Plane ≃ Plane) (h : ℝ ≃ ℝ) (μ : ℝ → ℝ → ℝ) (t : ℝ) : Space ≃ Space where
  toFun z := (h z.1, G (μ t z.1) z.2)
  invFun w := (h.symm w.1, (G (μ t (h.symm w.1))).symm w.2)
  left_inv z := by simp
  right_inv w := by simp

theorem smooth_skew {G : ℝ → Plane ≃ Plane}
    (hf : ContDiff ℝ ∞ (fun x : ℝ × Plane => G x.1 x.2))
    (hg : ContDiff ℝ ∞ (fun x : ℝ × Plane => (G x.1).symm x.2))
    {h : ℝ ≃ ℝ} {μ : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hi : ContDiff ℝ ∞ h.symm)
    (hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => μ p.1 p.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => skew G h μ z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => (skew G h μ z.1).symm z.2) := by
  have hp : ContDiff ℝ ∞ (fun x : ℝ × Space => x.2.1) := contDiff_snd.fst
  have hq : ContDiff ℝ ∞ (fun x : ℝ × Space => x.2.2) := contDiff_snd.snd
  exact ⟨(hh.comp hp).prodMk (hf.comp ((hm.comp (contDiff_fst.prodMk hp)).prodMk hq)),
    (hi.comp hp).prodMk (hg.comp ((hm.comp (contDiff_fst.prodMk (hi.comp hp))).prodMk hq))⟩

private lemma region : (Icc (0:ℝ) 1) ×ˢ box ⊆ ball (0 : Space) 2 := by
  rintro ⟨x,y,z⟩ ⟨⟨h₁,h₂⟩,hy,hz⟩
  simp only [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  change 0 ≤ x at h₁
  change x ≤ 1 at h₂
  change |y| ≤ 5/4 at hy
  change |z| ≤ 5/4 at hz
  exact ⟨by rw [abs_of_nonneg h₁]; linarith,by linarith,by linarith⟩

/-- Near a splitting center, every sufficiently large least period
occurs on the corresponding plane somewhere inside the test set. -/
theorem layer_birth {h : ℝ ≃ ℝ} {μ : ℝ → ℝ → ℝ} {b v a r : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) (hfix : h b = b) (hd : HasDerivAt h v b) (hv : |v| < 1)
    (ha : 0 < a) (hlocal : ∀ᶠ x in 𝓝 b, ∀ t, μ t x = a * (t - r))
    (V : Set ℝ) (hV : IsOpen V) (hr : r ∈ V) :
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ V, k+1 ∈ sinkPeriods (ball (0 : Space) 2) (skew smoothFamily h μ t) := by
  let φ := fun u : ℝ => u/a + r
  have hc : Continuous φ := (continuous_id.div_const _).add continuous_const
  have hn : φ ⁻¹' V ∈ 𝓝 (0:ℝ) := (hV.preimage hc).mem_nhds (by simpa [φ] using hr)
  filter_upwards [smooth_birth _ hn] with k hk
  obtain ⟨l,u,hlu,hsub,hs⟩ := hk
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hlu
  have he : μ (φ m) b = m := by
    rw [hlocal.self_of_nhds (φ m)]
    unfold φ
    rw [add_sub_cancel_right,mul_div_cancel₀ _ ha.ne']
  have hl : μ (φ m) =ᶠ[𝓝 b] fun _ => μ (φ m) b := by
    filter_upwards [hlocal] with x hx
    exact (hx _).trans (hlocal.self_of_nhds _).symm
  have hp : k+1 ∈ sinkPeriods box (smoothFamily (μ (φ m) b)) := by rw [he]; exact hs m hm
  obtain ⟨x,⟨hx,hc'⟩,hp'⟩ := product_lift hb hfix hd hv hl hp
  exact ⟨φ m,hsub hm,x,⟨hx.trans region,hc'⟩,hp'⟩

/-- No geometric, density or analytic assumptions. A smooth real family
of globally invertible maps and smooth inverses has infinitely many
distinct attracting periodic orbits in a fixed bounded region on a
dense Gδ of real parameters. Each finite multiplicity holds on an open
dense set. -/
theorem smooth_residual :
    ∃ F : ℝ → Space ≃ Space,
      ContDiff ℝ ∞ (fun z : ℝ × Space => F z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Space => (F z.1).symm z.2) ∧
      Coexistence (fun t => ⇑(F t)) (ball (0 : Space) 2) := by
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨a,μ,ha,hm,hlocal⟩ := controls r
  obtain ⟨g,hg,hbound,hrest⟩ := base_control
  obtain ⟨h,he,hh,hi⟩ := base_diffeo g hg hbound
  obtain ⟨hf,hfi⟩ := smooth_skew (G := smoothFamily) smooth_family smooth_family_inverse hh hi hm
  refine ⟨skew smoothFamily h μ,hf,hfi,coexistence_of_birth (StateC1.of_joint hf) isOpen_ball (range r) hr ?_⟩
  rintro _ ⟨n,rfl⟩ V hV hrn N
  obtain ⟨hzero,v,hv,hs⟩ := hrest n
  have hfix : h (level n) = level n := by rw [he,hzero,add_zero]
  have hd : HasDerivAt h (1+v) (level n) := by
    rw [show ⇑h = fun x => x + g x from funext he]
    exact (hasDerivAt_id' _).add hv
  have hb := layer_birth (level_mem n) hfix hd hs (ha n) (hlocal n) V hV hrn
  obtain ⟨k,⟨t,ht,hp⟩,hk⟩ := (hb.and (eventually_ge_atTop N)).exists
  exact ⟨t,ht,k+1,hp,Nat.lt_succ_of_le hk⟩

theorem single_diffeomorphism :
    ∃ f : Space ≃ Space, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (sinkOrbits (ball (0 : Space) 2) f).Infinite ∧
      ∀ N : ℕ, ∃ m ∈ sinkPeriods (ball (0 : Space) 2) f, N < m := by
  obtain ⟨F,hf,hi,_,_,_,hd,hgood,_⟩ := smooth_residual
  obtain ⟨t,ht⟩ := hd.nonempty
  have hc : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  exact ⟨F t,hf.comp hc,hi.comp hc,hgood t ht⟩

end QuadraticBirth.Layers

