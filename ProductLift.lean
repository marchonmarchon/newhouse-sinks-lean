import ExplicitBands

/-!
# Lifting localized sinks over a contracting fixed base point

If the fiber parameter is constant in a neighborhood of a fixed base
point, each finite return is locally a product there. This permits a
different neighborhood for each iterate. The phase map only needs the
derivative of the marked return supplied by `LocalSink`.
-/

open Set Filter Topology Function ClassicalNewhouse1996
namespace QuadraticBirth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem product_bound (A : ℝ →L[ℝ] ℝ) (L : X →L[ℝ] X)
    (hA : ‖A‖ < 1) (hL : ‖L‖ < 1) : ‖A.prodMap L‖ < 1 := by
  refine lt_of_le_of_lt ?_ (max_lt hA hL)
  apply ContinuousLinearMap.opNorm_le_bound
  · exact le_max_of_le_left (norm_nonneg _)
  intro w
  apply norm_prod_le_iff.mpr
  exact ⟨A.le_of_opNorm_le_of_le (le_max_left _ _) (norm_fst_le w),
    L.le_of_opNorm_le_of_le (le_max_right _ _) (norm_snd_le w)⟩

/-- The argument applies to arbitrary normed real fibers. No uniform
bound on the number of iterates is needed. -/
theorem lift_period_of_locally_constant {P : Type*} {g : P → X → X}
    {h : ℝ → ℝ} {μ : ℝ → P} {b r : ℝ} {k : ℕ} {B : Set ℝ} {U : Set X}
    (hb : b ∈ B) (hfix : h b = b) (hd : HasDerivAt h r b) (hr : |r| < 1)
    (hμ : μ =ᶠ[𝓝 b] fun _ => μ b) (hk : k ∈ sinkPeriods U (g (μ b))) :
    k ∈ sinkPeriods (B ×ˢ U) (fun p : ℝ × X => (h p.1, g (μ p.1) p.2)) := by
  let f := g (μ b)
  let F : ℝ × X → ℝ × X := fun p => (h p.1, g (μ p.1) p.2)
  have hs : Semiconj (fun x => (b,x)) f F := by
    intro x
    simp [F,f,hfix]
  have ht (j : ℕ) : Tendsto (h^[j]) (𝓝 b) (𝓝 b) := by
    have hx : h^[j] b = b := (show IsFixedPt h b from hfix).iterate j
    simpa only [hx] using (HasDerivAt.iterate b hd hfix j).continuousAt.tendsto
  have hpath (j : ℕ) : ∀ᶠ a in 𝓝 b, ∀ y : X,
      F^[j] (a,y) = (h^[j] a, f^[j] y) := by
    induction j with
    | zero => exact Eventually.of_forall fun _ _ => rfl
    | succ j ih =>
      filter_upwards [ih,(ht j).eventually hμ] with a ha he
      intro y
      rw [iterate_succ_apply',ha,iterate_succ_apply',iterate_succ_apply']
      change (h (h^[j] a), g (μ (h^[j] a)) (f^[j] y)) = _
      rw [show μ (h^[j] a) = μ b from he]
  obtain ⟨x,⟨hloc,n,e,o,z,L,hn,hx,hper,hD,hsmall⟩,hperiod⟩ := hk
  let E := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  have hloc' : orbitSet F (b,x) ⊆ B ×ˢ U := by
    rintro _ ⟨j,rfl⟩
    change F^[j] (b,x) ∈ B ×ˢ U
    have he : (b,f^[j] x) = F^[j] (b,x) := hs.iterate_right j x
    rw [← he]
    exact ⟨hb,hloc ⟨j,rfl⟩⟩
  have hper' : IsPeriodicPt F n (b,x) := hper.map hs
  have hleast : minimalPeriod F (b,x) = k := by
    rw [← hperiod]
    apply Nat.dvd_antisymm
    · exact ((isPeriodicPt_minimalPeriod f x).map hs).minimalPeriod_dvd
    · let d := minimalPeriod F (b,x)
      have he : (b,f^[d] x) = F^[d] (b,x) := hs.iterate_right d x
      have hp : IsPeriodicPt f d x :=
        congrArg Prod.snd (he.trans (isPeriodicPt_minimalPeriod F (b,x)).eq)
      exact hp.minimalPeriod_dvd
  let A := ContinuousLinearMap.toSpanSingleton ℝ (r^n)
  have hA : ‖A‖ < 1 := by
    rw [show ‖A‖ = ‖r^n‖ from ContinuousLinearMap.norm_toSpanSingleton _,
      Real.norm_eq_abs,abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr hn.ne'
  have hprod : HasFDerivAt (Prod.map (h^[n]) (chartReturn f n e o)) (A.prodMap L) (b,z) :=
    HasFDerivAt.prodMap (p := (b,z)) (HasDerivAt.iterate b hd hfix n).hasFDerivAt hD
  have heq : chartReturn F n E (0,o) =ᶠ[𝓝 (b,z)]
      Prod.map (h^[n]) (chartReturn f n e o) := by
    have hfst : Tendsto (Prod.fst : ℝ × X → ℝ) (𝓝 (b,z)) (𝓝 b) := continuous_fst.tendsto _
    filter_upwards [hfst.eventually (hpath n)] with w hw
    have hin : ((0,o) : ℝ × X) + E.symm w = (w.1,o + e.symm w.2) := by
      change (0 + w.1,o + e.symm w.2) = _
      rw [zero_add]
    rw [chartReturn,hin,hw]
    change (h^[n] w.1 - 0,e (f^[n] (o + e.symm w.2) - o)) = _
    rw [sub_zero]
    rfl
  refine ⟨(b,x),⟨hloc',n,E,(0,o),(b,z),A.prodMap L,hn,?_,hper',
    hprod.congr_of_eventuallyEq heq, product_bound _ _ hA hsmall⟩,hleast⟩
  change (b,x) = (0+b,o + e.symm z)
  rw [zero_add,hx]

/-- Specialization to the explicit smooth family. -/
theorem product_lift {h μ : ℝ → ℝ} {b r : ℝ} {k : ℕ}
    (hb : b ∈ Icc (0:ℝ) 1) (hfix : h b = b) (hd : HasDerivAt h r b)
    (hr : |r| < 1) (hμ : μ =ᶠ[𝓝 b] fun _ => μ b)
    (hk : k ∈ sinkPeriods box (smoothFamily (μ b))) :
    k ∈ sinkPeriods ((Icc (0:ℝ) 1) ×ˢ box)
      (fun z : ℝ × Plane => (h z.1, smoothFamily (μ z.1) z.2)) :=
  lift_period_of_locally_constant (g := fun u => smoothFamily u) hb hfix hd hr hμ hk

end QuadraticBirth

