import FlexMap

/-!
# Uniform control of the physical derivatives on the padded rectangles

The topology on maps controls the three derivatives of orders zero,
one and two simultaneously on a compact set. We apply this to the two
affine strips and the quadratic gate, retaining the boundary estimates.
-/

noncomputable section
open Set Filter Topology Function Newhouse QuadraticBirth
namespace LinkedHorseshoe.Flex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem curry_one (f : E → E) (z : E) :
    continuousMultilinearCurryFin1 ℝ E E (iteratedFDeriv ℝ 1 f z) =
      fderiv ℝ f z := by
  apply ContinuousLinearMap.ext
  intro x
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]

variable {r : ℕ}

/-- Uniform control of the first three jets in a compact-open neighborhood. -/
theorem compact_jets (hr : 2 ≤ r) (G : CrDiffeo r E)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F : CrDiffeo r E in 𝓝 G, ∀ z ∈ K, ‖F z - G z‖ < ε ∧
      ‖fderiv ℝ (⇑F) z - fderiv ℝ (⇑G) z‖ < ε ∧
      ‖iteratedFDeriv ℝ 2 (⇑F) z - iteratedFDeriv ℝ 2 (⇑G) z‖ < ε := by
  have h (j : ℕ) (hj : j ≤ r) : ∀ᶠ F : CrDiffeo r E in 𝓝 G, ∀ z ∈ K,
      dist (iteratedFDeriv ℝ j (⇑G) z) (iteratedFDeriv ℝ j (⇑F) z) < ε :=
    Metric.tendstoUniformlyOn_iff.mp
      (CrDiffeo.tendsto_iff.mp (show Tendsto id (𝓝 G) (𝓝 G) from tendsto_id) j hj K hK)
      ε hε
  filter_upwards [h 0 (by omega),h 1 (by omega),h 2 hr] with F hv hd hdd
  intro z hz
  have h₀ := hv z hz
  have h₁ := hd z hz
  have h₂ := hdd z hz
  rw [← (continuousMultilinearCurryFin0 ℝ E E).isometry.dist_eq,
    continuousMultilinearCurryFin0_apply,continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,dist_comm,dist_eq_norm] at h₀
  rw [← (continuousMultilinearCurryFin1 ℝ E E).isometry.dist_eq,curry_one,curry_one,
    dist_comm,dist_eq_norm] at h₁
  rw [dist_comm,dist_eq_norm] at h₂
  exact ⟨h₀,h₁,h₂⟩

theorem strip_deriv (b : Bool) (z : Plane) :
    HasFDerivAt (stripModel b) (QuadraticBirth.diagonal (1/3) (5/2)) z := by
  let c : Plane := (side b,-(5/2)*foot b)
  have h : stripModel b = fun w => c + QuadraticBirth.diagonal (1/3) (5/2) w := by
    funext w
    apply Prod.ext
    · rfl
    · change (5/2)*(w.2-foot b) = -(5/2)*foot b + (5/2)*w.2
      ring
  rw [h]
  exact (QuadraticBirth.diagonal (1/3) (5/2)).hasFDerivAt.const_add c

theorem strip_second (b : Bool) (z : Plane) : iteratedFDeriv ℝ 2 (stripModel b) z = 0 := by
  have h : fderiv ℝ (stripModel b) =
      fun _ => QuadraticBirth.diagonal (1/3) (5/2) := funext fun p => (strip_deriv b p).fderiv
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_two_apply,h,fderiv_const_apply]
  rfl

/-- Unscaled estimates before solving for the inverse vertical coordinate. -/
structure JetBounds (F : CrDiffeo r Plane) (ε : ℝ) : Prop where
  value : ∀ b z, z ∈ slab b → ‖F z - stripModel b z‖ < ε
  first : ∀ b z, z ∈ slab b →
    ‖fderiv ℝ (⇑F) z - QuadraticBirth.diagonal (1/3) (5/2)‖ < ε
  second : ∀ b x y, x ∈ slab b → y ∈ slab b →
    ‖fderiv ℝ (⇑F) x - fderiv ℝ (⇑F) y‖ ≤ ε * ‖x-y‖
  gate0 : ∀ z ∈ gateBox, ‖F z - gateModel z‖ < ε
  gate1 : ∀ z ∈ gateBox, ‖fderiv ℝ (⇑F) z - fderiv ℝ gateModel z‖ < ε

theorem slab_compact (b : Bool) : IsCompact (slab b) := isCompact_Icc.prod isCompact_Icc

theorem gate_compact : IsCompact gateBox := isCompact_Icc.prod isCompact_Icc

theorem eventually_jets (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in 𝓝 (base r), JetBounds F ε := by
  have h := eventually_all.mpr (fun b => compact_jets hr (base r) (slab_compact b) hε)
  filter_upwards [h,compact_jets hr (base r) gate_compact hε] with F hs hg
  constructor
  · intro b z hz
    rw [← (slab_germ r b hz).self_of_nhds]
    exact (hs b z hz).1
  · intro b z hz
    rw [← (strip_deriv b z).fderiv,← (slab_germ r b hz).fderiv_eq]
    exact (hs b z hz).2.1
  · intro b x y hx hy
    have h2 : ContDiff ℝ 2 (⇑F) := F.regular.of_le (by exact_mod_cast hr)
    have h1 : ContDiff ℝ 1 (fderiv ℝ (⇑F)) := h2.fderiv_right (by norm_num)
    have hc : Convex ℝ (slab b) := (convex_Icc _ _).prod (convex_Icc _ _)
    refine hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h1.differentiable one_ne_zero z) ?_ hy hx
    intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have hh := (hs b z hz).2.2
    rw [((slab_germ r b hz).iteratedFDeriv ℝ 2).self_of_nhds,strip_second,sub_zero] at hh
    exact hh.le
  · intro z hz
    rw [← (gate_germ r hz).self_of_nhds]
    exact (hg z hz).1
  · intro z hz
    rw [← (gate_germ r hz).fderiv_eq]
    exact (hg z hz).2.1

end LinkedHorseshoe.Flex

