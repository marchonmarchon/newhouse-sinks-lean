import FlexLimit
import FlexOrbit
import FlexGate
import ManifoldPass
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! Assemble the two tangent directions at the entrance and exit and
give the derivative a rank-one decomposition in physical coordinates. -/
def normal (s : ℝ) : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ
theorem normal_apply (s : ℝ) (z : Plane) : normal s z = z.2 - s*z.1 := rfl

def region : Set Plane := Ioo (-1/100:ℝ) (1+1/100) ×ˢ Ioo (-1/100:ℝ) (1+1/100)
theorem open_region : IsOpen region := isOpen_Ioo.prod isOpen_Ioo
theorem region_mem (z : Pt) : pt z ∈ region := by
  have h (x : I) : x.val ∈ Ioo (-1/100:ℝ) (1+1/100) :=
    ⟨by linarith [x.property.1],by linarith [x.property.2]⟩
  exact ⟨h _,h _⟩

def hole : Set Plane := Prod.fst ⁻¹' Ioo (1/3+1/100:ℝ) (2/3-1/100)
theorem hole_open : IsOpen hole := isOpen_Ioo.preimage continuous_fst

theorem reached {R : Path} {Q : ℕ → Path} {u : ℕ → ℝ} {v : ℝ}
    (hc : ∀ i, Tendsto (fun n => (Q n).A i) atTop (𝓝 (R.A i)))
    (hb : ∀ n i, i ≤ n → ‖(Q n).run (1,u n) i‖ ≤ 1)
    (hv : R.Bounded v) : Tendsto u atTop (𝓝 v) := by
  obtain ⟨t,ht,ht'⟩ := Path.converges (Q := Q) (u := u) hc (fun i =>
    (eventually_ge_atTop i).mono fun n hn => hb n i hn)
  rwa [Path.unique hv ht']

theorem profile_of_estimates {J : ℕ → Op} {s t : ℝ} (R : ℕ → Path)
    (u : ℕ → ℝ) (P : ℕ → Op)
    (hu : Tendsto u atTop (𝓝 s))
    (ht : Tendsto (fun n => (R n).dir n) atTop (𝓝 t))
    (hp : ∀ n, ‖P n‖ ≤ (41/100:ℝ)^n)
    (hm : ∀ n, ‖(R n).scale n • P n‖ ≤ (9/10:ℝ)^n)
    (he : ∀ n (z : Plane), J n z = P n z +
      ((R n).scale n * (z.2-u n*z.1)) • axis ((R n).dir n)) :
    ∃ D : RankProfile J (normal s) (axis t), ∀ n, D.t n = (R n).scale n := by
  have h₁ : Continuous normal :=
    continuous_const.sub (continuous_id.smul continuous_const)
  exact ⟨⟨P,fun n => (R n).scale n,fun n => normal (u n),fun n => axis ((R n).dir n),
    squeeze_zero_norm hp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
    squeeze_zero_norm hm (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
    (h₁.tendsto _).comp hu,ht.prodMk_nhds tendsto_const_nhds,Eventually.of_forall he⟩,fun _ => rfl⟩

namespace Good
variable {r : ℕ} {F : CrDiffeo r Plane} (G : Good F)

include G in
lemma avoids (b : Bool) (x y : I) :
    (G.C.stable b (x,y)).val ∉ Ioo (1/3+1/100:ℝ) (2/3-1/100) := by
  intro h
  have hh := abs_le.mp (G.left b x y)
  cases b <;> norm_num [side] at hh <;>
    linarith [x.property.1,x.property.2,h.1,h.2]

theorem pass {s t : Code} {a v : I} {d e : ℝ}
    (ha : a.val ∈ Ioo (1/3+1/100:ℝ) (2/3-1/100))
    (hw : F (leaf G.C.dual t v,v.val) = (a.val,leaf G.C s a))
    (ht : normal d (fderiv ℝ (⇑F) (leaf G.C.dual t v,v.val) (axis e)) = 0)
    (z : ℕ → ℕ → Pt) (w : ℕ → Code)
    (h : ∀ n i, i < n →
      (z n (i+1)).1 = G.C.stable (w n i) ((z n i).1, (z n (i+1)).2) ∧
      (z n i).2 = G.C.unstable (w n i) ((z n i).1, (z n (i+1)).2))
    (hin : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (G.C.forwardCode s a i)))
    (hout : ∀ i, Tendsto (fun n => (z n (n-i)).swap) atTop
      (𝓝 (G.C.dual.forwardCode t v i)))
    (D : RankProfile (passJac F (fun n => pt (z n 0))) (normal d) (axis e)) :
    ∃ H : ManifoldTarget.PassData F region, H.profile.t = D.t := by
  refine ⟨⟨(a.val,leaf G.C s a),(leaf G.C.dual t v,v.val),axis e,normal d,
    fun n => pt (z n 0),hole,hole_open,ha,?_,?_,?_,?_,D,?_,hw,ht⟩,rfl⟩
  · have h0 := (hin 0).fst_nhds
    rw [G.C.forward_initial] at h0
    exact (continuous_subtype_val.tendsto _ |>.comp h0).prodMk_nhds
      ((continuous_subtype_val.tendsto _).comp (hin 0).snd_nhds)
  · have h₁ := (hout 0).fst_nhds
    rw [G.C.dual.forward_initial] at h₁
    simp_rw [fun n => G.realizes_segment (h n) n le_rfl]
    exact ((continuous_subtype_val.tendsto _).comp (hout 0).snd_nhds).prodMk_nhds
      ((continuous_subtype_val.tendsto _).comp h₁)
  · intro n i hi
    rw [G.realizes_segment (h n) i hi]
    exact region_mem _
  · rintro n (_|i) hi hi'
    · omega
    rw [G.realizes_segment (h n) _ hi']
    change (z n (i+1)).1.val ∉ Ioo _ _
    rw [(h n i hi').1]
    exact G.avoids _ _ _
  · refine ⟨(0,1),ContinuousLinearMap.snd ℝ ℝ ℝ,?_,rfl⟩
    simp [normal_apply]
end Good

end LinkedHorseshoe.Flex
