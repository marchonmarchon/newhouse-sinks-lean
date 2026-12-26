import RankProfile
import Mathlib.Tactic.Module

/-!
# Closing a near return by a small derivative change

For a long saddle pass with one dominant direction, let G be the limiting
transition derivative. Tangency means m(Gu) = 0. At each finite pass apply a
small tilt after the transition. The dominant part of the corrected derivative
then squares to zero exactly. Both mixed terms go to zero by dissipation.
-/
noncomputable section
open Filter Topology Function ClassicalNewhouse1996
namespace Newhouse
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma apply_limit {A : ℕ → X →L[ℝ] Y} {B : X →L[ℝ] Y} {x : ℕ → X} {u : X}
    (hA : Tendsto A atTop (𝓝 B)) (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun i => A i (x i)) atTop (𝓝 (B u)) := by
  have h : Continuous (fun z : (X →L[ℝ] Y) × X => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (hA.prodMk_nhds hx)

private lemma rank_limit {m : ℕ → X →L[ℝ] ℝ} {l : X →L[ℝ] ℝ} {x : ℕ → X} {u : X}
    (hm : Tendsto m atTop (𝓝 l)) (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun i => (m i).smulRight (x i)) atTop (𝓝 (l.smulRight u)) :=
  apply_limit (((ContinuousLinearMap.smulRightL ℝ X X).continuous.tendsto _).comp hm) hx

lemma square_decay {A R : ℕ → X →L[ℝ] X} {T : X →L[ℝ] X} {t : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 T))
    (hm : Tendsto (fun n => t n • A n) atTop (𝓝 0))
    (hnil : ∀ᶠ n in atTop, R n * R n = 0) :
    Tendsto (fun n => (A n + t n • R n)^2) atTop (𝓝 0) := by
  have h := ((hA.mul hA).add (hm.mul hR)).add (hR.mul hm)
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hnil] with n hn
  simp only [pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hn,smul_zero,add_zero,
    add_assoc,add_comm,add_left_comm]

theorem sink_of_return_square {f : X → X} {p : X} {k : ℕ} {T : X →L[ℝ] X}
    (hk : 0 < k) (hfix : IsPeriodicPt f k p)
    (hd : HasFDerivAt (f^[k]) T p) (hsmall : ‖T^2‖ < 1) :
    LocalSink Set.univ f p := by
  have h : HasFDerivAt (f^[k+k]) (T^2) p := by
    rw [iterate_add,pow_two]
    have hg : HasFDerivAt (f^[k]) T (f^[k] p) := by rw [hfix.eq]; exact hd
    exact hg.comp p hd
  refine ⟨Set.subset_univ _,k+k,ContinuousLinearEquiv.refl ℝ X,0,p,T^2,by omega,
    by simp,hfix.add hfix,?_,hsmall⟩
  have he : chartReturn f (k+k) (ContinuousLinearEquiv.refl ℝ X) 0 = f^[k+k] := by
    funext x
    simp [chartReturn]
  rwa [he]

/-- Tilt of a long first return at a tangency. The perturbation tends
to zero in operator norm. Its effect on the large component is exact. -/
theorem RankProfile.tilt {J : ℕ → X →L[ℝ] X} {m : X →L[ℝ] ℝ} {u : X}
    (D : RankProfile J m u) (dual : ∃ (e : X) (d : X →L[ℝ] ℝ), m e = 1 ∧ d u = 1)
    {B : ℕ → X →L[ℝ] X} {G : X ≃L[ℝ] X}
    (hB : Tendsto B atTop (𝓝 (G : X →L[ℝ] X))) (ht : m (G u) = 0) :
    ∃ L : ℕ → X →L[ℝ] X, Tendsto L atTop (𝓝 0) ∧
      Tendsto (fun n => (((1+L n)*B n)*J n)^2) atTop (𝓝 0) := by
  obtain ⟨e,d,hme,hdu⟩ := dual
  let ψ := d.comp (G.symm : X →L[ℝ] X)
  let v := fun n => B n (D.dir n)
  have hv : Tendsto v atTop (𝓝 (G u)) := apply_limit hB D.last
  have hψ : Tendsto (fun n => ψ (v n)) atTop (𝓝 1) := by
    have h := (ψ.continuous.tendsto _).comp hv
    simpa [ψ,Function.comp_def,hdu] using h
  have hd : Tendsto (fun n => ψ (v n) * D.cov n e) atTop (𝓝 1) := by
    simpa [hme] using hψ.mul (apply_limit D.first (tendsto_const_nhds (x := e)))
  let c := fun n => -(D.cov n (v n)) / (ψ (v n) * D.cov n e)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [ht,neg_zero,zero_div] using
      ((apply_limit D.first hv).neg.div hd one_ne_zero)
  let L := fun n => c n • ψ.smulRight e
  have hL : Tendsto L atTop (𝓝 0) := by
    simpa only [zero_smul] using hc.smul (tendsto_const_nhds (x := ψ.smulRight e))
  let K := fun n => (1+L n)*B n
  have hK : Tendsto K atTop (𝓝 (G : X →L[ℝ] X)) := by
    simpa only [add_zero,one_mul] using
      ((tendsto_const_nhds (x := (1 : X →L[ℝ] X))).add hL).mul hB
  let w := fun n => K n (D.dir n)
  have hw : Tendsto w atTop (𝓝 (G u)) := apply_limit hK D.last
  have vanish : ∀ᶠ n in atTop, D.cov n (w n) = 0 := by
    filter_upwards [hd.eventually_ne one_ne_zero] with n hn
    change D.cov n ((1+L n) (v n)) = 0
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,L,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,
      smul_eq_mul]
    rw [show c n * (ψ (v n) * D.cov n e) =
      -D.cov n (v n) from div_mul_cancel₀ _ hn,add_neg_cancel]
  let R := fun n => (D.cov n).smulRight (w n)
  have hn : ∀ᶠ n in atTop, R n * R n = 0 := by
    filter_upwards [vanish] with n hn
    apply ContinuousLinearMap.ext
    intro z
    simp [R,hn]
  have hp : Tendsto (fun n => K n * D.P n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hK.mul D.small
  have hm : Tendsto (fun n => D.t n • (K n * D.P n)) atTop (𝓝 0) := by
    simpa only [mul_smul_comm,mul_zero] using hK.mul D.mixed
  refine ⟨L,hL,(square_decay hp (rank_limit D.first hw) hm hn).congr' ?_⟩
  filter_upwards [D.decomp] with n hd'
  change (K n * D.P n + D.t n • R n)^2 = (K n * J n)^2
  congr 1
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,R,ContinuousLinearMap.smulRight_apply,hd',map_add,map_smul,
    mul_smul,w]

end Newhouse
