import SupportedLift
import ManifoldPass

/-!
# Recovering local representatives along a lifted perturbation

The patch condition identifies a manifold value by applying the inverse
chart to a model value. Since the inverse chart is a total function in
Lean, this condition alone need not put every model value in the chart
target. Along a connected family, a model value that starts in the
target and agrees there with a continuous path stays on that path.
-/

noncomputable section
open Function Set Filter Topology LocalPerturbation Metric
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget.Lift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {p : E} {χ : ContDiffBump p}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
private theorem unique_path {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {u v : A → E} (hu : Continuous u) (hv : Continuous v)
    (ht : ∀ a, v a ∈ c.target) (he : ∀ a, c.symm (u a) = c.symm (v a))
    {a₀ : A} (h₀ : u a₀ = v a₀) (a : A) : u a = v a := by
  have hset : {a | u a = v a} = u ⁻¹' c.target := by
    ext b
    exact ⟨fun hb => show u b ∈ c.target from (show u b = v b from hb).symm ▸ ht b,
      fun hb => c.symm.injOn hb (ht b) (he b)⟩
  have ho : IsOpen {a | u a = v a} := hset ▸ c.open_target.preimage hu
  have hc : IsClopen {a | u a = v a} := ⟨isClosed_eq hu hv, ho⟩
  exact (show a ∈ {a | u a = v a} by rw [hc.eq_univ ⟨a₀, h₀⟩]; trivial)

variable [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The local extension assertion for the affine perturbations, with an
arbitrary prescribed neighborhood W in the open family. Agreement holds
simultaneously on the part of V landing in the chart target. -/
theorem realize (Z : Zone c χ) {U : Set (Maps r E M)} (ho : IsOpen U)
    {V : Set E} {G : U → CrDiffeo r E} (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t)) (t : U) {W : Set U} (hW : W ∈ 𝓝 t) :
    ∀ᶠ a in 𝓝 (0 : Param E), ∃ s ∈ W, s.val = post c χ t.val a ∧
      EqOn (⇑(G s)) (shift χ a ∘ G t) (V ∩ (G t) ⁻¹' c.target) := by
  have hmem : ∀ᶠ a in 𝓝 (0 : Param E), post c χ t.val a ∈ Subtype.val '' W :=
    (tendsto_post Z t.val).eventually (ho.isOpenMap_subtype_val.image_mem_nhds hW)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hmem.and
    ((eventually_post Z t.val).and ((eventually_continuous Z t.val).and (eventually_target Z))))
  let B := ball (0 : Param E) ρ
  letI : PreconnectedSpace B := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let b₀ : B := ⟨0, mem_ball_self hρ⟩
  have hB (b : B) : post c χ t.val b.val ∈ U := by
    obtain ⟨s, _, hs⟩ := (hball b.property).1
    exact hs ▸ s.property
  let σ : B → U := fun b => ⟨post c χ t.val b.val, hB b⟩
  have hσ : Continuous σ := by
    have hc : Continuous (fun b : B => post c χ t.val b.val) := by
      apply continuous_iff_continuousAt.mpr
      intro b
      exact (hball b.property).2.2.1.comp continuous_subtype_val.continuousAt
    exact hc.subtype_mk hB
  have h₀ : σ b₀ = t := Subtype.ext (post_zero Z t.val)
  filter_upwards [ball_mem_nhds (0 : Param E) hρ] with a ha
  let b : B := ⟨a, ha⟩
  refine ⟨σ b, ?_, rfl, ?_⟩
  · obtain ⟨s, hs, he⟩ := (hball ha).1
    have he' : s = σ b := Subtype.ext he
    rwa [← he']
  rintro x ⟨hx, hx'⟩
  let u : B → E := fun d => G (σ d) x
  let v : B → E := fun d => shift χ d.val (G t x)
  have hu : Continuous u := CrDiffeo.continuous_eval.comp
    ((hg.comp hσ).prodMk continuous_const)
  have hv : Continuous v := (smooth_shift χ).continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  have ht : ∀ d, v d ∈ c.target := fun d => (hball d.property).2.2.2 hx'
  have he (d : B) : c.symm (u d) = c.symm (v d) := by
    unfold u v
    rw [← (hp (σ d)).step x hx]
    change post c χ t.val d.val (c.symm x) = _
    rw [(hball d.property).2.1, comp_apply, (hp t).step x hx, paste_symm hx']
  have hstart : u b₀ = v b₀ := by
    change G (σ b₀) x = shift χ 0 (G t x)
    rw [h₀, shift_zero, id_eq]
  exact unique_path hu hv ht he hstart b

end Newhouse.ManifoldTarget.Lift
