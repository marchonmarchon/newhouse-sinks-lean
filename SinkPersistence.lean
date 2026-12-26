import ClassicalNewhouse1996
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuation of a marked sink with preservation of its least period

The return in LocalSink can be any positive multiple of the least period.
Commutation and local uniqueness handle this distinction. Parameters need
only have a topology.
-/
noncomputable section
open Set Filter Topology Metric Function ClassicalNewhouse1996
namespace Newhouse
variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous family with a jointly continuous derivative in the state. -/
structure StateC1 (F : P → X → X) : Prop where
  joint : Continuous (fun a : P × X => F a.1 a.2)
  diff : ∀ p x, DifferentiableAt ℝ (F p) x
  deriv : Continuous (fun a : P × X => fderiv ℝ (F a.1) a.2)

namespace StateC1
variable {F G : P → X → X}

theorem of_derivatives (h : Continuous (fun a : P × X => F a.1 a.2))
    (L : P × X → X →L[ℝ] X) (hc : Continuous L)
    (hd : ∀ p x, HasFDerivAt (F p) (L (p,x)) x) : StateC1 F := by
  refine ⟨h, fun p x => (hd p x).differentiableAt, ?_⟩
  have heq : (fun a : P × X => fderiv ℝ (F a.1) a.2) = L := by
    funext a
    exact (hd a.1 a.2).fderiv
  rw [heq]
  exact hc

theorem comp (hg : StateC1 G) (hf : StateC1 F) :
    StateC1 (fun p => G p ∘ F p) := by
  have hc := continuous_fst.prodMk hf.joint
  exact of_derivatives (hg.joint.comp hc)
    (fun a : P × X => (fderiv ℝ (G a.1) (F a.1 a.2)).comp (fderiv ℝ (F a.1) a.2))
    ((hg.deriv.comp hc).clm_comp hf.deriv)
    (fun p x => (hg.diff p (F p x)).hasFDerivAt.comp x (hf.diff p x).hasFDerivAt)

theorem iterate (hf : StateC1 F) (n : ℕ) : StateC1 (fun p => (F p)^[n]) := by
  induction n with
  | zero =>
    exact of_derivatives continuous_snd (fun _ : P × X => ContinuousLinearMap.id ℝ X)
      continuous_const (fun _ x => hasFDerivAt_id x)
  | succ n ih => exact ih.comp hf

theorem chart (hf : StateC1 F) (n : ℕ) (e : X ≃L[ℝ] X) (o : X) :
    StateC1 (fun p => chartReturn (F p) n e o) := by
  have hin : StateC1 (fun _ : P => fun z : X => o + e.symm z) :=
    of_derivatives (continuous_const.add (e.symm.continuous.comp continuous_snd))
      (fun _ => (e.symm : X →L[ℝ] X)) continuous_const
      (fun _ _ => (e.symm : X →L[ℝ] X).hasFDerivAt.const_add o)
  have hout : StateC1 (fun _ : P => fun z : X => e (z - o)) :=
    of_derivatives (e.continuous.comp (continuous_snd.sub continuous_const))
      (fun _ => (e : X →L[ℝ] X)) continuous_const (fun _ x => by
        exact (e : X →L[ℝ] X).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const o))
  exact hout.comp ((hf.iterate n).comp hin)

variable [CompleteSpace X]

private theorem fixed_on_ball (g : X → X) (z : X) (r k : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hlt : k < 1)
    (hmove : dist (g z) z < (1-k)*r)
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, dist (g x) (g y) ≤ k * dist x y) :
    ∃ y ∈ closedBall z r, g y = y := by
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hm : MapsTo g (closedBall z r) (closedBall z r) := by
    intro x hx
    rw [mem_closedBall]
    calc
      dist (g x) z ≤ dist (g x) (g z) + dist (g z) z := dist_triangle _ _ _
      _ ≤ k*r + (1-k)*r := add_le_add
        ((hlip x hx z hz).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) hk)) hmove.le
      _ = r := by ring
  have hc : ContractingWith (⟨k,hk⟩ : NNReal) (hm.restrict g _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact hlt
    · exact fun x y => hlip _ x.property _ y.property
  obtain ⟨y,hy,hfix,_⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc hz (edist_ne_top _ _)
  exact ⟨y,hy,hfix⟩

/-- A local selection, continuous at the marked parameter. The last
clause gives uniqueness on a fixed neighborhood independent of q. -/
theorem continue_fixed (hf : StateC1 F) {p : P} {z : X}
    (hfix : F p z = z) (hd : ‖fderiv ℝ (F p) z‖ < 1) :
    ∃ y : P → X, Tendsto y (𝓝 p) (𝓝 z) ∧ ∃ r : ℝ, 0 < r ∧
      ∀ᶠ q in 𝓝 p, F q (y q) = y q ∧ ‖fderiv ℝ (F q) (y q)‖ < 1 ∧
        ∀ w ∈ closedBall z r, F q w = w → w = y q := by
  classical
  obtain ⟨k,hdk,hk⟩ := exists_between hd
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hdk.le
  have hnear : {a : P × X | ‖fderiv ℝ (F a.1) a.2‖ < k} ∈ 𝓝 (p,z) :=
    (isOpen_lt hf.deriv.norm continuous_const).mem_nhds hdk
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp hV
  have hb : ∀ q ∈ U, ∀ x ∈ closedBall z r, ‖fderiv ℝ (F q) x‖ < k :=
    fun q hq x hx => hUV (show (q,x) ∈ U ×ˢ V from ⟨hq,hball hx⟩)
  have hlip : ∀ q ∈ U, ∀ x ∈ closedBall z r, ∀ w ∈ closedBall z r,
      dist (F q x) (F q w) ≤ k * dist x w := by
    intro q hq x hx w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hf.diff q u) (fun u hu => (hb q hq u hu).le) hw hx
  have hz : Tendsto (fun q => F q z) (𝓝 p) (𝓝 z) := by
    have ht : Continuous (fun q => F q z) :=
      hf.joint.comp (continuous_id.prodMk continuous_const)
    simpa only [hfix] using ht.tendsto p
  have hmove : ∀ᶠ q in 𝓝 p, dist (F q z) z < (1-k)*r :=
    hz.eventually (ball_mem_nhds _ (mul_pos (sub_pos.mpr hk) hr))
  let S := {q | q ∈ U ∧ dist (F q z) z < (1-k)*r}
  have hS : S ∈ 𝓝 p := inter_mem hU hmove
  have hex : ∀ q, ∃ w : X, q ∈ S → w ∈ closedBall z r ∧ F q w = w := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨w,hw,hfixed⟩ := fixed_on_ball (F q) z r k hr hk0 hk hq.2 (hlip q hq.1)
      exact ⟨w,fun _ => ⟨hw,hfixed⟩⟩
    · exact ⟨z,fun h => (hq h).elim⟩
  choose y hy using hex
  refine ⟨y,?_,r,hr,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall : ∀ᶠ q in 𝓝 p, dist (F q z) z < (1-k)*ε :=
      hz.eventually (ball_mem_nhds _ (mul_pos (sub_pos.mpr hk) hε))
    filter_upwards [hS,hsmall] with q hq hsmallq
    obtain ⟨hmem,heq⟩ := hy q hq
    have he := hlip q hq.1 _ hmem z (mem_closedBall_self hr.le)
    rw [heq] at he
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hk).le
    linarith [dist_triangle (y q) (F q z) z]
  · filter_upwards [hS] with q hq
    obtain ⟨hmem,heq⟩ := hy q hq
    refine ⟨heq,(hb q hq.1 _ hmem).trans hk,?_⟩
    intro w hw hfixed
    have he := hlip q hq.1 w hw _ hmem
    rw [heq,hfixed] at he
    by_contra hne
    exact (not_lt_of_ge he) (mul_lt_of_lt_one_left (dist_pos.mpr hne) hk)

end StateC1

variable {F : P → X → X} {U : Set X} {p : P} {x : X}

theorem StateC1.tendsto_orbit (hf : StateC1 F) {y : P → X}
    (hy : Tendsto y (𝓝 p) (𝓝 x)) (n : ℕ) :
    Tendsto (fun q => (F q)^[n] (y q)) (𝓝 p) (𝓝 ((F p)^[n] x)) :=
  ((hf.iterate n).joint.tendsto (p,x)).comp (tendsto_id.prodMk_nhds hy)

private theorem eventually_distinct {a b : P → X} {u v : X}
    (ha : Tendsto a (𝓝 p) (𝓝 u)) (hb : Tendsto b (𝓝 p) (𝓝 v)) (hne : u ≠ v) :
    ∀ᶠ q in 𝓝 p, a q ≠ b q := by
  have hopen : IsOpen {w : X × X | w.1 ≠ w.2} := isOpen_ne_fun continuous_fst continuous_snd
  exact (ha.prodMk_nhds hb).eventually (hopen.mem_nhds (show (u,v) ∈ _ from hne))

private theorem chart_periodic {f : X → X} {n : ℕ} {z : X}
    (e : X ≃L[ℝ] X) (o : X) (h : IsPeriodicPt f n (o + e.symm z)) :
    chartReturn f n e o z = z := by
  change f^[n] (o + e.symm z) = o + e.symm z at h
  unfold chartReturn
  rw [h,add_comm o (e.symm z),add_sub_cancel_right,e.apply_symm_apply]

private theorem chart_sum (f : X → X) (n m : ℕ) (e : X ≃L[ℝ] X) (o z : X) :
    chartReturn f n e o (chartReturn f m e o z) = chartReturn f (n+m) e o z := by
  simp only [chartReturn, ContinuousLinearEquiv.symm_apply_apply, iterate_add_apply]
  rw [add_comm o (_ - o),sub_add_cancel]

variable [CompleteSpace X]

/-- Nearby maps have a sink through a nearby mark, with the original
least period and every iterate still in the open localization region. -/
theorem StateC1.continue_sink (hf : StateC1 F) (hU : IsOpen U)
    (hx : LocalSink U (F p) x) :
    ∃ y : P → X, Tendsto y (𝓝 p) (𝓝 x) ∧
      ∀ᶠ q in 𝓝 p, LocalSink U (F q) (y q) ∧
        minimalPeriod (F q) (y q) = minimalPeriod (F p) x := by
  have hper := localSink_periodic hx
  obtain ⟨hsub,n,e,o,z,L,hn,rfl,hperiod,hL,hsmall⟩ := hx
  let x := o + e.symm z
  let m := minimalPeriod (F p) x
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts hper
  have hfix := chart_periodic e o hperiod
  have hd : ‖fderiv ℝ (chartReturn (F p) n e o) z‖ < 1 := by rwa [hL.fderiv]
  obtain ⟨v,hv,r,hr,hev⟩ := (hf.chart n e o).continue_fixed (p := p) (z := z) hfix hd
  let y := fun q => o + e.symm (v q)
  have hy : Tendsto y (𝓝 p) (𝓝 x) :=
    tendsto_const_nhds.add ((e.symm.continuous.tendsto z).comp hv)
  have hshort : Tendsto (fun q => chartReturn (F q) m e o (v q)) (𝓝 p) (𝓝 z) := by
    have ht : Tendsto (fun q => chartReturn (F q) m e o (v q)) (𝓝 p)
        (𝓝 (chartReturn (F p) m e o z)) :=
      ((hf.chart m e o).joint.tendsto (p,z)).comp (tendsto_id.prodMk_nhds hv)
    rwa [chart_periodic e o (show IsPeriodicPt (F p) m x from isPeriodicPt_minimalPeriod _ _)] at ht
  have hloc : ∀ᶠ q in 𝓝 p, ∀ j : Fin m, (F q)^[j.val] (y q) ∈ U := by
    apply eventually_all.mpr
    intro j
    exact (hf.tendsto_orbit hy j.val).eventually (hU.mem_nhds (hsub ⟨j.val,rfl⟩))
  have hsep : ∀ᶠ q in 𝓝 p, ∀ j : Fin m, 0 < j.val → (F q)^[j.val] (y q) ≠ y q := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < j.val
    · have hne : (F p)^[j.val] x ≠ x := by
        intro heq
        exact (not_le_of_gt j.isLt) (IsPeriodicPt.minimalPeriod_le hj (show IsPeriodicPt (F p) j.val x from heq))
      exact (eventually_distinct (hf.tendsto_orbit hy j.val) hy hne).mono fun _ h _ => h
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  refine ⟨y,hy,?_⟩
  filter_upwards [hev, hshort.eventually (closedBall_mem_nhds z hr), hloc, hsep]
    with q hq hnear hinside havoid
  have hlong : chartReturn (F q) n e o (v q) = v q := hq.1
  have hmf : chartReturn (F q) m e o (v q) = v q := by
    apply hq.2.2 _ hnear
    rw [chart_sum, Nat.add_comm n m, ← chart_sum, hlong]
  have hp : IsPeriodicPt (F q) m (y q) := chart_fixed_is_periodic _ _ _ _ _ hmf
  refine ⟨⟨?_,n,e,o,v q,_,hn,rfl,chart_fixed_is_periodic _ _ _ _ _ hlong,
    ((hf.chart n e o).diff q (v q)).hasFDerivAt,hq.2.1⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    change (F q)^[j] (y q) ∈ U
    rw [← hp.iterate_mod_apply j]
    exact hinside ⟨_,Nat.mod_lt j hm⟩
  · exact least_period_from_first_return _ _ m hm hp {y q} rfl
      (fun j hj hjm => havoid ⟨j,hjm⟩ hj)

theorem StateC1.isOpen_sinkPeriod (hf : StateC1 F) (hU : IsOpen U) (m : ℕ) :
    IsOpen {p | m ∈ sinkPeriods U (F p)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨x,hx,hper⟩
  obtain ⟨y,_,hev⟩ := hf.continue_sink hU hx
  filter_upwards [hev] with q hq
  exact ⟨y q,hq.1,hq.2.trans hper⟩

/-- Distinctness of orbits can be tested at one mark against a finite
list of forward iterates of the other mark. -/
private theorem orbit_rotate {f : X → X} {x : X} {j m : ℕ} (hp : IsPeriodicPt f m x)
    (hj : j < m) : orbitSet f (f^[j] x) = orbitSet f x := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+j,iterate_add_apply _ _ _ _⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i+(m-j),?_⟩
    change f^[i+(m-j)] (f^[j] x) = f^[i] x
    rw [iterate_add_apply, ← iterate_add_apply f (m-j) j, Nat.sub_add_cancel hj.le,hp.eq]

/-- The witnesses are entire periodic orbits. Several may have the same period. -/
def AtLeast (n : ℕ) (U : Set X) (f : X → X) : Prop :=
  ∃ a : Fin n → Set X, Injective a ∧ ∀ i, a i ∈ sinkOrbits U f

theorem atLeast_of_infinite {f : X → X} (h : (sinkOrbits U f).Infinite)
    (n : ℕ) : AtLeast n U f := by
  let b := h.natEmbedding _
  refine ⟨fun i => (b i.val).val,?_,fun i => (b i.val).property⟩
  exact fun _ _ he => Fin.ext (b.injective (Subtype.ext he))

theorem StateC1.isOpen_atLeast (hf : StateC1 F) (hU : IsOpen U) (n : ℕ) :
    IsOpen {q | AtLeast n U (F q)} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨a,ha,hmem⟩
  have hpts : ∀ i, ∃ x, LocalSink U (F p) x ∧ a i = orbitSet (F p) x := hmem
  choose x hx he using hpts
  choose y hy hev using fun i => hf.continue_sink hU (hx i)
  let m := fun i => minimalPeriod (F p) (x i)
  have hm : ∀ i, 0 < m i := fun i => minimalPeriod_pos_of_mem_periodicPts (localSink_periodic (hx i))
  have hsep : ∀ᶠ q in 𝓝 p, ∀ i j, ∀ k : Fin (m i),
      i ≠ j → (F q)^[k.val] (y i q) ≠ y j q := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i ≠ j
    · have hne : (F p)^[k.val] (x i) ≠ x j := by
        intro heq
        apply hij
        apply ha
        rw [he i, he j, ← heq]
        exact (orbit_rotate (isPeriodicPt_minimalPeriod _ _) k.isLt).symm
      exact (eventually_distinct (hf.tendsto_orbit (hy i) k.val) (hy j) hne).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  filter_upwards [eventually_all.mpr hev,hsep] with q hq havoid
  refine ⟨fun i => orbitSet (F q) (y i q),?_,fun i => ⟨_,(hq i).1,rfl⟩⟩
  intro i j hij
  have hj : y j q ∈ orbitSet (F q) (y i q) := by
    change orbitSet (F q) (y i q) = orbitSet (F q) (y j q) at hij
    rw [hij]
    exact ⟨0,rfl⟩
  obtain ⟨k,hk⟩ := hj
  have hp : IsPeriodicPt (F q) (m i) (y i q) := by
    change IsPeriodicPt (F q) (minimalPeriod (F p) (x i)) _
    rw [← (hq i).2]
    exact isPeriodicPt_minimalPeriod _ _
  by_contra hne
  exact havoid i j ⟨k % m i,Nat.mod_lt k (hm i)⟩ hne ((hp.iterate_mod_apply k).trans hk)

/-- Infinitely many localized sinks at one parameter give robust finite
coexistence in every neighborhood of that parameter. -/
theorem StateC1.finite_coexistence (hf : StateC1 F) (hU : IsOpen U)
    (h : (sinkOrbits U (F p)).Infinite) (n : ℕ) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, AtLeast n U (F q) :=
  ⟨_,hf.isOpen_atLeast hU n,atLeast_of_infinite h n,fun _ hq => hq⟩

end Newhouse
