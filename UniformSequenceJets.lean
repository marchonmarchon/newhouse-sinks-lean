import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section

/-! Uniform lifting of coordinate jets to the Banach space of bounded
sequences. Pointwise differentiability alone is insufficient: the little-o
remainders must be uniform in the symbolic time index. -/
namespace UniformSequenceJets
open Filter Asymptotics
open scoped Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Seq (V : Type*) [MetricSpace V] := BoundedContinuousFunction ℕ V

/-- Assemble a uniformly bounded family of coordinate linear maps. -/
noncomputable def assemble (A : ℕ → X →L[ℝ] V) (M : ℝ)
    (hM : ∀ i x, ‖A i x‖ ≤ M * ‖x‖) : X →L[ℝ] Seq V :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun i => A i x) (M * ‖x‖) (fun i => hM i x)
      map_add' := by
        intro x y
        ext i
        simp
      map_smul' := by
        intro c x
        ext i
        simp } M (by
          intro x
          apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
          intro i
          simpa using hM i x)

@[simp] theorem assemble_apply (A : ℕ → X →L[ℝ] V) (M : ℝ)
    (hM : ∀ i x, ‖A i x‖ ≤ M * ‖x‖) (x : X) (i : ℕ) :
    assemble A M hM x i = A i x := by
  rfl

theorem assemble_bound (A : ℕ → X →L[ℝ] V) (M : ℝ)
    (hM : ∀ i x, ‖A i x‖ ≤ M * ‖x‖) (x : X) :
    ‖assemble A M hM x‖ ≤ M * ‖x‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro i
  simpa using hM i x

/-- Assembly also works for a family of bilinear jets, viewed as
linear maps into continuous linear maps. -/
noncomputable def assemble₂ (B : ℕ → X →L[ℝ] (X →L[ℝ] V))
    (M : ℝ) (hM : 0 ≤ M) (hB : ∀ i x, ‖B i x‖ ≤ M * ‖x‖) :
    X →L[ℝ] (X →L[ℝ] Seq V) := by
  let A : X → X →L[ℝ] Seq V := fun x =>
    assemble (fun i => B i x) (M * ‖x‖) (fun i y =>
      (ContinuousLinearMap.le_opNorm (B i x) y).trans
        (mul_le_mul_of_nonneg_right (hB i x) (norm_nonneg y)))
  have ha : ∀ x y i, A x y i = B i x y := by intro x y i; rfl
  refine LinearMap.mkContinuous { toFun := A, map_add' := ?_, map_smul' := ?_ } M ?_
  · intro x y
    ext z i
    simp [ha]
  · intro c x
    ext z i
    simp [ha]
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg x))
    intro y
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro i
    change ‖B i x y‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm (B i x) y).trans
      (mul_le_mul_of_nonneg_right (hB i x) (norm_nonneg y))

@[simp] theorem assemble₂_apply (B : ℕ → X →L[ℝ] (X →L[ℝ] V))
    (M : ℝ) (hM : 0 ≤ M) (hB : ∀ i x, ‖B i x‖ ≤ M * ‖x‖)
    (x y : X) (i : ℕ) : assemble₂ B M hM hB x y i = B i x y := by
  rfl

/-- Uniform first-order remainder implies Fréchet differentiability
in the supremum norm, not just coordinatewise differentiability. -/
theorem derivative_of_uniform_remainder (F : X → Seq V) (p : X)
    (A : ℕ → X →L[ℝ] V) (M : ℝ) (hM : ∀ i x, ‖A i x‖ ≤ M * ‖x‖)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, ∀ i,
      ‖F q i - F p i - A i (q-p)‖ ≤ ε * ‖q-p‖) :
    HasFDerivAt F (assemble A M hM) p := by
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h ε hε] with q hq
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro i
  simpa using hq i

/-- A uniform quadratic Taylor bound supplies the required little-o. -/
theorem derivative_of_quadratic_remainder (F : X → Seq V) (p : X)
    (A : ℕ → X →L[ℝ] V) (M C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ i x, ‖A i x‖ ≤ M * ‖x‖)
    (h : ∀ᶠ q in 𝓝 p, ∀ i,
      ‖F q i - F p i - A i (q-p)‖ ≤ C * ‖q-p‖^2) :
    HasFDerivAt F (assemble A M hM) p := by
  apply derivative_of_uniform_remainder F p A M hM
  intro ε hε
  have hr : 0 < ε / (C+1) := div_pos hε (by linarith)
  filter_upwards [h, Metric.ball_mem_nhds p hr] with q hq hball
  have hsmall : ‖q-p‖ < ε/(C+1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  have ht : ‖q-p‖*(C+1) < ε := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hsmall
  intro i
  refine (hq i).trans ?_
  have hmul : C*‖q-p‖ ≤ ε := by nlinarith [norm_nonneg (q-p)]
  nlinarith [mul_le_mul_of_nonneg_right hmul (norm_nonneg (q-p))]

/-- Second-order lifting: uniform small-o in each coordinate operator
norm gives small-o in the assembled operator norm. -/
theorem second_derivative_of_uniform_remainder
    (L : X → X →L[ℝ] Seq V) (A : X → ℕ → X →L[ℝ] V)
    (hL : ∀ q x i, L q x i = A q i x) (p : X)
    (B : ℕ → X →L[ℝ] (X →L[ℝ] V)) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ i x, ‖B i x‖ ≤ M * ‖x‖)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, ∀ i,
      ‖A q i - A p i - B i (q-p)‖ ≤ ε * ‖q-p‖) :
    HasFDerivAt L (assemble₂ B M hM hB) p := by
  refine (hasFDerivAtFilter_iff_isLittleO (𝕜 := ℝ) (f := L) (f' := assemble₂ B M hM hB) (x := p) (L := 𝓝 p)).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h ε hε] with q hq
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg (q-p)))
  intro x
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro i
  change ‖L q x i - L p x i - assemble₂ B M hM hB (q-p) x i‖ ≤ _
  rw [hL,hL,assemble₂_apply]
  have ht := (ContinuousLinearMap.le_opNorm (A q i - A p i - B i (q-p)) x).trans
    (mul_le_mul_of_nonneg_right (hq i) (norm_nonneg x))
  simpa using ht

/-- Evaluation is a contraction, used to recover the actual leaf from
the entire orbit sequence. -/
noncomputable def eval (i : ℕ) : Seq V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun z => z i, map_add' := by intro x y; rfl,
      map_smul' := by intro c x; rfl } 1 (by
      intro z
      simpa using BoundedContinuousFunction.norm_coe_le_norm z i)

@[simp] theorem eval_apply (i : ℕ) (z : Seq V) : eval i z = z i := rfl

/-- The stencil contains a parameter and previous/current/next states.
At time zero, the previous state is harmless and can be ignored. -/
abbrev Domain (V : Type*) [MetricSpace V] := ℝ × Seq V
abbrev Stencil (V : Type*) := ℝ × (V × (V × V))

noncomputable def stencil (i : ℕ) : Domain V →L[ℝ] Stencil V :=
  LinearMap.mkContinuous
    { toFun := fun q => (q.1, q.2 (i-1), q.2 i, q.2 (i+1))
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl } 1 (by
        intro q
        simp only [one_mul, Prod.norm_def]
        apply max_le (le_max_left _ _)
        apply max_le
        · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 (i-1)).trans (le_max_right _ _)
        · apply max_le
          · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 i).trans (le_max_right _ _)
          · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 (i+1)).trans (le_max_right _ _))

@[simp] theorem stencil_apply (i : ℕ) (q : Domain V) :
    stencil i q = (q.1,q.2 (i-1),q.2 i,q.2 (i+1)) := rfl

theorem stencil_bound (i : ℕ) (q : Domain V) : ‖stencil i q‖ ≤ ‖q‖ := by
  rw [stencil_apply]
  simp only [Prod.norm_def]
  apply max_le (le_max_left _ _)
  apply max_le
  · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 (i-1)).trans (le_max_right _ _)
  · apply max_le
    · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 i).trans (le_max_right _ _)
    · exact (BoundedContinuousFunction.norm_coe_le_norm q.2 (i+1)).trans (le_max_right _ _)

/-- Apply the uniform lifting theorem to an actual nearest-neighbor
sequence operator, using only finite-dimensional stencil Taylor bounds. -/
theorem stencil_derivative (F : Domain V → Seq V)
    (f : ℕ → Stencil V → V) (hf : ∀ q i, F q i = f i (stencil i q))
    (p : Domain V) (D : ℕ → Stencil V →L[ℝ] V)
    (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hD : ∀ i, ‖D i‖ ≤ M)
    (hTaylor : ∀ᶠ q in 𝓝 p, ∀ i,
      ‖f i (stencil i q) - f i (stencil i p) - D i (stencil i q-stencil i p)‖ ≤
        C * ‖stencil i q-stencil i p‖^2) :
    ∃ L : Domain V →L[ℝ] Seq V, HasFDerivAt F L p ∧
      ∀ x i, L x i = D i (stencil i x) := by
  let A : ℕ → Domain V →L[ℝ] V := fun i => (D i).comp (stencil i)
  have hA : ∀ i x, ‖A i x‖ ≤ M*‖x‖ := by
    intro i x
    change ‖D i (stencil i x)‖ ≤ _
    exact ((ContinuousLinearMap.le_opNorm (D i) (stencil i x)).trans
      (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (stencil_bound i x) hM)
  refine ⟨assemble A M hA, ?_, ?_⟩
  · apply derivative_of_quadratic_remainder F p A M C hC hA
    filter_upwards [hTaylor] with q hq
    intro i
    simp only [hf]
    change ‖f i (stencil i q)-f i (stencil i p)-D i (stencil i (q-p))‖ ≤ _
    rw [map_sub]
    refine (hq i).trans ?_
    have hs := stencil_bound i (q-p)
    rw [map_sub] at hs
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) hC
  · intro x i
    rfl

/-- Precomposition by a stencil has operator norm at most one. -/
noncomputable def precomposeStencil (i : ℕ) :
    (Stencil V →L[ℝ] V) →L[ℝ] (Domain V →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun D : Stencil V →L[ℝ] V => D.comp (stencil i)
      map_add' := by intro D E; apply ContinuousLinearMap.ext; intro x; rfl
      map_smul' := by intro c D; apply ContinuousLinearMap.ext; intro x; rfl } 1 (by
        intro D
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
        intro x
        change ‖D (stencil i x)‖ ≤ _
        exact (ContinuousLinearMap.le_opNorm D (stencil i x)).trans
          (mul_le_mul_of_nonneg_left (stencil_bound i x) (norm_nonneg D)))

@[simp] theorem precomposeStencil_apply (i : ℕ) (D : Stencil V →L[ℝ] V)
    (x : Domain V) : precomposeStencil i D x = D (stencil i x) := rfl

theorem precomposeStencil_bound (i : ℕ) (D : Stencil V →L[ℝ] V) :
    ‖precomposeStencil i D‖ ≤ ‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
  intro x
  rw [precomposeStencil_apply]
  exact (ContinuousLinearMap.le_opNorm D (stencil i x)).trans
    (mul_le_mul_of_nonneg_left (stencil_bound i x) (norm_nonneg D))

/-- The Hessian field is also lifted from finite-dimensional stencils.
No sequence-space differentiability assumption is needed. -/
theorem stencil_second_derivative
    (L : Domain V → Domain V →L[ℝ] Seq V)
    (D : ℕ → Stencil V → Stencil V →L[ℝ] V)
    (hL : ∀ q x i, L q x i = D i (stencil i q) (stencil i x))
    (p : Domain V) (J : ℕ → Stencil V →L[ℝ] (Stencil V →L[ℝ] V))
    (M : ℝ) (hM : 0 ≤ M) (hJ : ∀ i, ‖J i‖ ≤ M)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, ∀ i,
      ‖D i (stencil i q)-D i (stencil i p)-J i (stencil i q-stencil i p)‖ ≤
        ε * ‖stencil i q-stencil i p‖) :
    ∃ B : Domain V →L[ℝ] (Domain V →L[ℝ] Seq V), HasFDerivAt L B p ∧
      ∀ x y, ‖B x y‖ ≤ M*‖x‖*‖y‖ := by
  let A : Domain V → ℕ → Domain V →L[ℝ] V :=
    fun q i => precomposeStencil i (D i (stencil i q))
  let C : ℕ → Domain V →L[ℝ] (Domain V →L[ℝ] V) :=
    fun i => (precomposeStencil i).comp ((J i).comp (stencil i))
  have hC : ∀ i x, ‖C i x‖ ≤ M*‖x‖ := by
    intro i x
    change ‖precomposeStencil i (J i (stencil i x))‖ ≤ _
    exact (precomposeStencil_bound i _).trans
      (((ContinuousLinearMap.le_opNorm (J i) (stencil i x)).trans
        (mul_le_mul_of_nonneg_right (hJ i) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (stencil_bound i x) hM))
  refine ⟨assemble₂ C M hM hC, ?_, ?_⟩
  · apply second_derivative_of_uniform_remainder L A (by intro q x i; exact hL q x i) p C M hM hC
    intro ε hε
    filter_upwards [hTaylor ε hε] with q hq
    intro i
    change ‖precomposeStencil i (D i (stencil i q))-precomposeStencil i (D i (stencil i p))-
      precomposeStencil i (J i (stencil i (q-p)))‖ ≤ _
    rw [← map_sub, ← map_sub, map_sub (stencil i)]
    refine (precomposeStencil_bound i _).trans ((hq i).trans ?_)
    have ht := stencil_bound i (q-p)
    rw [map_sub] at ht
    exact mul_le_mul_of_nonneg_left ht hε.le
  · intro x y
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro i
    rw [assemble₂_apply]
    exact (ContinuousLinearMap.le_opNorm (C i x) y).trans
      (mul_le_mul_of_nonneg_right (hC i x) (norm_nonneg y))

end UniformSequenceJets
