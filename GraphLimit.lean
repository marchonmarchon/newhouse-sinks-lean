import GraphData

/-!
# Closedness of the unit C¹,¹ graph class under pointwise limits

Along one ultrafilter refining the filter at infinity, compactness of the
derivative ball gives pointwise limits for the linear maps. The quadratic
Taylor estimate identifies these as derivatives. Using the same filter at
every point retains the two-point estimate for the derivative.
-/
open Set Filter Topology Metric QuadraticBirth
namespace Newhouse.Graph
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem Admissible.quadratic_remainder {f : Plane → Y} (hf : Admissible f) (x y : Plane) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ ‖y-x‖ * ‖y-x‖ := by
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.reg.differentiable one_ne_zero z) _ (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall, dist_eq_norm])
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  exact (hf.lip z x).trans hz

private theorem derivative_of_remainder {f : Plane → Y} {L : Plane →L[ℝ] Y} {x : Plane}
    (h : ∀ y, ‖f y - f x - L (y-x)‖ ≤ ‖y-x‖ * ‖y-x‖) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [closedBall_mem_nhds (0 : Plane) hc] with y hy
  rw [mem_closedBall, dist_zero_right] at hy
  have hxy := h (x+y)
  rw [add_sub_cancel_left] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

variable [FiniteDimensional ℝ Y]

private theorem derivative_cluster (D : ℕ → Plane →L[ℝ] Y)
    (h : ∀ n, ‖D n‖ ≤ 1) :
    ∃ d, Tendsto D (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 d) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hmem : closedBall (0 : Plane →L[ℝ] Y) 1 ∈ Ultrafilter.map D u := by
    change ∀ᶠ n in (u : Filter ℕ), D n ∈ closedBall (0 : Plane →L[ℝ] Y) 1
    exact Eventually.of_forall (fun n => by simpa only [mem_closedBall, dist_zero_right] using h n)
  obtain ⟨d, _, hd⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_closedBall _ _) _ hmem
  rw [Ultrafilter.coe_map] at hd
  exact ⟨d,hd⟩

theorem admissible_of_limit {g : ℕ → Plane → Y} {G : Plane → Y}
    (ha : ∀ n, Admissible (g n))
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Admissible G := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  choose L hL using fun x => derivative_cluster (fun n => fderiv ℝ (g n) x)
    (fun n => (ha n).der x)
  have hu (x : Plane) : Tendsto (fun n => g n x) (u : Filter ℕ) (𝓝 (G x)) :=
    (ht x).mono_left (Ultrafilter.of_le _)
  have hh (x : Plane) : HasFDerivAt G (L x) x := by
    apply derivative_of_remainder
    intro y
    have hc : Continuous (fun A : Plane →L[ℝ] Y => A (y-x)) :=
      continuous_id.clm_apply continuous_const
    exact le_of_tendsto (((hu y).sub (hu x)).sub
      ((hc.tendsto _).comp (hL x))).norm
      (Eventually.of_forall fun n => (ha n).quadratic_remainder x y)
  have he : fderiv ℝ G = L := funext fun x => (hh x).fderiv
  have hLip (x y : Plane) : ‖L x - L y‖ ≤ ‖x-y‖ :=
    le_of_tendsto ((hL x).sub (hL y)).norm (Eventually.of_forall fun n => (ha n).lip x y)
  constructor
  · rw [contDiff_one_iff_fderiv, he]
    have hlip : LipschitzWith 1 L :=
      lipschitzWith_iff_norm_sub_le.mpr fun x y => by simpa using hLip x y
    exact ⟨fun x => (hh x).differentiableAt, hlip.continuous⟩
  · exact fun x => le_of_tendsto (ht x).norm (Eventually.of_forall fun n => (ha n).val x)
  · rw [he]
    exact fun x => le_of_tendsto (hL x).norm (Eventually.of_forall fun n => (ha n).der x)
  · rw [he]
    exact hLip

omit [FiniteDimensional ℝ Y] in
private theorem tendsto_moving_base {g : ℕ → Plane → Y} {G : Plane → Y}
    (ha : ∀ n, Admissible (g n))
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    {u : ℕ → Plane} {x : Plane} (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => g (n+1) (u n)) atTop (𝓝 (G x)) := by
  have hdist (n : ℕ) : ‖g (n+1) (u n) - g (n+1) x‖ ≤ ‖u n - x‖ := by
    simpa only [one_mul] using (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (ha (n+1)).reg.differentiable one_ne_zero z)
      (fun z _ => (ha (n+1)).der z) (mem_univ x) (mem_univ (u n))
  have hnorm : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0) := by
    simpa using (hx.sub (tendsto_const_nhds (x := x))).norm
  have hsub := squeeze_zero_norm hdist hnorm
  have hadd : Tendsto (fun n => g (n+1) x) atTop (𝓝 (G x)) :=
    (ht x).comp (tendsto_add_atTop_nat 1)
  simpa using hsub.add hadd

theorem invariant_of_sequence {r : ℕ} {F : CrDiffeo r (Plane × Y)}
    {g : ℕ → Plane → Y} (ha : ∀ n, Admissible (g n))
    (hd : ∀ n x, ‖g (n+1) x - g n x‖ ≤ (1/2:ℝ)^n)
    (hstep : ∀ n x, g (n+1) (horizontal F (g n) x) = (F (x,g n x)).2) :
    ∃ f : Plane → Y, Admissible f ∧ ∀ x, f (horizontal F f x) = (F (x,f x)).2 := by
  have hc (x : Plane) : CauchySeq (fun n => g n x) := by
    apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
    intro n
    rw [dist_comm, dist_eq_norm, one_mul]
    exact hd n x
  choose f ht using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨f,admissible_of_limit ha ht,?_⟩
  intro x
  have he : Tendsto (fun n => F (x,g n x)) atTop (𝓝 (F (x,f x))) :=
    (F.homeo.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (ht x))
  have h1 : Tendsto (fun n => horizontal F (g n) x) atTop (𝓝 (horizontal F f x)) := he.fst_nhds
  have hcomp := tendsto_moving_base ha ht h1
  simp only [hstep] at hcomp
  exact tendsto_nhds_unique hcomp he.snd_nhds

end Newhouse.Graph
