import ChartTransport

/-! # Physical first-return estimates from a local coordinate model -/
noncomputable section
open Filter Topology Function Set Metric
namespace Newhouse.LocalModel
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : Y → Y} {g : X → X} (C : LocalModel f g)
  {q w : X} {m : X →L[ℝ] ℝ} {u : X}

theorem derivative (hg : ∀ x, ‖x‖ ≤ 1 → DifferentiableAt ℝ g x)
    (x : X) (n : ℕ) (h : ∀ j ≤ n, ‖g^[j] x‖ ≤ 1) :
    fderiv ℝ (f^[n]) (C.put x) = (fderiv ℝ C.put (g^[n] x)).comp
      ((fderiv ℝ (g^[n]) x).comp (fderiv ℝ C.get (C.put x))) := by
  obtain ⟨he,hd⟩ := C.germ hg x n h
  have hx : ‖x‖ ≤ 1 := h 0 (Nat.zero_le _)
  have hi := ((C.invJet x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hu : Tendsto C.get (𝓝 (C.put x)) (𝓝 x) := by
    simpa only [C.undo hx] using hi.continuousAt.tendsto
  have hdi : HasFDerivAt (g^[n]) (fderiv ℝ (g^[n]) x) (C.get (C.put x)) := by
    rw [C.undo hx]; exact hd.hasFDerivAt
  have hd' := hdi.comp (C.put x) hi
  have ht := ((C.jet _ (h n le_rfl)).differentiableAt one_ne_zero).hasFDerivAt
  have hp : HasFDerivAt (C.put ∘ (g^[n] ∘ C.get))
      ((fderiv ℝ C.put (g^[n] x)).comp ((fderiv ℝ (g^[n]) x).comp
        (fderiv ℝ C.get (C.put x)))) (C.put x) := by
    apply HasFDerivAt.comp _ _ hd'
    rw [comp_apply,C.undo hx]; exact ht
  apply HasFDerivAt.fderiv
  apply hp.congr_of_eventuallyEq
  filter_upwards [C.right x hx,hu.eventually he] with y hy hey
  simpa only [comp_apply,hy] using hey

theorem physical (hg : ∀ x, ‖x‖ ≤ 1 → DifferentiableAt ℝ g x)
    (hq : ‖q‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (P : Passage g q w m u) (inside : ∀ n j, j ≤ n → ‖g^[j] (P.x n)‖ ≤ 1) :
    Nonempty (Passage f (C.put q) (C.put w)
      (m.comp (fderiv ℝ C.get (C.put q))) (fderiv ℝ C.put w u)) := by
  let A := fun n => fderiv ℝ C.put (g^[n] (P.x n))
  let B := fun n => fderiv ℝ C.get (C.put (P.x n))
  have hA : Tendsto A atTop (𝓝 (fderiv ℝ C.put w)) :=
    ((C.jet w hw).continuousAt_fderiv one_ne_zero).tendsto.comp P.exit
  have he : Tendsto (fun n => C.put (P.x n)) atTop (𝓝 (C.put q)) :=
    (C.jet q hq).continuousAt.tendsto.comp P.entry
  have hB : Tendsto B atTop (𝓝 (fderiv ℝ C.get (C.put q))) :=
    ((C.invJet q hq).continuousAt_fderiv one_ne_zero).tendsto.comp he
  have hpath (n j : ℕ) (hj : j ≤ n) :
      f^[j] (C.put (P.x n)) = C.put (g^[j] (P.x n)) :=
    (C.germ hg _ j (fun i hi => inside n i (hi.trans hj))).1.self_of_nhds
  refine ⟨⟨fun n => C.put (P.x n),he,?_,?_,?_,P.profile.transport hA hB ?_⟩⟩
  · exact ((C.jet w hw).continuousAt.tendsto.comp P.exit).congr'
      (Eventually.of_forall fun n => (hpath n n le_rfl).symm)
  · obtain ⟨r,hr,ha⟩ := P.away
    have hget : Tendsto C.get (𝓝 (C.put q)) (𝓝 q) := by
      simpa only [C.undo hq] using (C.invJet q hq).continuousAt.tendsto
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hget (ball_mem_nhds q hr))
    refine ⟨δ/2,half_pos hδ,?_⟩
    filter_upwards [ha] with n hn
    intro j hj hjn
    apply lt_of_lt_of_le (half_lt_self hδ)
    by_contra! hbad
    have hh : C.get (f^[j] (C.put (P.x n))) ∈ ball q r := hsub hbad
    rw [hpath n j hjn,C.undo (inside n j hjn)] at hh
    exact (not_lt_of_ge (hn j hj hjn).le) hh
  · obtain ⟨v,d,hm,hd⟩ := P.normal
    refine ⟨fderiv ℝ C.put q v,d.comp (fderiv ℝ C.get (C.put w)),?_,?_⟩
    · rw [ContinuousLinearMap.comp_apply,C.dUndo hq,hm]
    · rw [ContinuousLinearMap.comp_apply,C.dUndo hw,hd]
  · exact Eventually.of_forall fun n => C.derivative hg _ n (inside n)

end Newhouse.LocalModel
