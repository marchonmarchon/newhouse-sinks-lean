import MovingTangency
import OrbitTilt

/-!
# From two independently approximated laminations to ambient sinks

The two sets of realizable jets below involve different orbit segments.
There is no pairing, crossing, or tangency hypothesis on these segments.
The gap argument selects a common limiting jet. A single supported
perturbation then gives an actual chart loop.
-/
noncomputable section
open NewhouseGap Set Filter Topology Metric
namespace Newhouse
namespace Fold

abbrev Phase := ℝ × ℝ
abbrev Jet := Phase × Phase
variable {r : ℕ} {F : CrDiffeo r Phase} {g : Phase → Phase}

def outgoing (F : CrDiffeo r Phase) (C : LocalModel F g) (O : Set Phase) : Set Jet :=
  {z | ∃ (b : ℝ) (k : ℕ), ‖b‖ ≤ 1 ∧ 0 < k ∧ (⇑F)^[k] (C.put (0,b)) = z.1 ∧
    (∀ j, 0 < j → j < k → (⇑F)^[j] (C.put (0,b)) ∉ O) ∧
    ∃ c : ℝ, fderiv ℝ ((⇑F)^[k]) (C.put (0,b)) (fderiv ℝ C.put (0,b) (0,1)) = c • z.2}

def incoming (F : CrDiffeo r Phase) (C : LocalModel F g) (O : Set Phase) : Set Jet :=
  {z | ∃ (a : ℝ) (m : ℕ), ‖a‖ ≤ 1 ∧ a ≠ 0 ∧ (⇑F)^[m] z.1 = C.put (a,0) ∧
    (∀ j, 0 < j → j ≤ m → (⇑F)^[j] z.1 ∉ O) ∧
    (fderiv ℝ C.get (C.put (a,0)) (fderiv ℝ ((⇑F)^[m]) z.1 z.2)).2 = 0}

/-- First-entrance and last-exit jets may accumulate with unrelated flight times. -/
theorem close_jet (hr : 1 ≤ r) (C : LocalModel F g) (H : SaddleBlock g)
    {O : Set Phase} (ho : IsOpen O) (sep : ∀ w, ‖w‖ ≤ 1 → F (C.put w) ∉ O)
    {z : Jet} (hz : z.1 ∈ O) (hn : z.2 ≠ 0)
    (hu : z ∈ closure (outgoing F C O)) (hs : z ∈ closure (incoming F C O)) :
    F ∈ closure (CrDiffeo.loops r Phase ℝ) := by
  obtain ⟨R,hR,hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let χ : ContDiffBump z.1 := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have far : ∀ w, w ∉ O → χ.rOut < dist w z.1 :=
    fun w hw => lt_of_not_ge fun h => hw (hball (mem_closedBall.mpr h))
  obtain ⟨U,hU,tu⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨S,hS,ts⟩ := mem_closure_iff_seq_limit.mp hs
  unfold outgoing at hU
  unfold incoming at hS
  simp only [mem_setOf_eq] at hU hS
  choose b k hb hk hit ahead du using hU
  choose a m ha off land back ds using hS
  have tapp : Tendsto (fun n => (⇑F)^[k n] (C.put (0,b n))) atTop (𝓝 z.1) := by
    simp_rw [hit]
    exact tu.fst_nhds
  let A : NearContact ℝ F χ :=
    ⟨g,C,H,fun w hw => far _ (sep w hw),a,b,k,m,fun n => (S n).1,
      fun n => (U n).2,fun n => (S n).2,z.2,ha,hb,off,hk,tapp,ts.fst_nhds,tu.snd_nhds,ts.snd_nhds,hn,
      fun n j hj hj' => far _ (ahead n j hj hj'),
      fun n j hj hj' => far _ (back n j hj hj'),land,du,ds⟩
  exact A.mem_closure hr

def graphJet (h : ℝ → ℝ) (u : ℝ) : Jet := ((u,h u),(1,deriv h u))

variable {K J : Frame} {p q : ℝ}

/-- One-sided approximation of plaque jets in a protected open set. -/
structure Realization (F : CrDiffeo r Phase) (G : MovingGraphs K J p q) where
  g : Phase → Phase
  C : LocalModel F g
  H : SaddleBlock g
  O : Set Phase
  opened : IsOpen O
  separated : ∀ w, ‖w‖ ≤ 1 → F (C.put w) ∉ O
  inside : ∀ x ∈ K.carrier, ∀ u ∈ Ioo p q, (u,G.U x u) ∈ O
  upper : ∀ x ∈ K.carrier, ∀ u ∈ Ioo p q, graphJet (G.U x) u ∈ closure (outgoing F C O)
  lower : ∀ y ∈ J.carrier, ∀ u ∈ Ioo p q, graphJet (G.S y) u ∈ closure (incoming F C O)

theorem Realization.close {G : MovingGraphs K J p q} (A : Realization F G)
    (hr : 1 ≤ r) (ht : G.Touch) : F ∈ closure (CrDiffeo.loops r Phase ℝ) := by
  obtain ⟨x,hx,y,hy,u,hu,eq,deq,_⟩ := ht
  have hj : graphJet (G.U x) u = graphJet (G.S y) u := by simp only [graphJet,eq,deq]
  exact close_jet hr A.C A.H A.opened A.separated (z := graphJet (G.U x) u) (A.inside x hx u hu)
    (by simp [graphJet]) (A.upper x hx u hu) (hj.symm ▸ A.lower y hy u hu)

/-- The frames, the saddle chart and the bounds are allowed to vary with F. -/
structure Configuration (F : CrDiffeo r Phase) where
  K : Frame
  J : Frame
  p : ℝ
  q : ℝ
  G : MovingGraphs K J p q
  A : Realization F G
  s : ℝ
  t : ℝ
  hs : 0 < s
  ht : 0 < t
  hk : Thick K s
  hj : Thick J t
  product : 1 ≤ (G.ratio*s)*t
  left : G.value K.lo J.lo < 0
  cross : 0 < G.value K.hi J.lo
  right : G.value K.hi J.hi < 0

theorem Configuration.mem_closure (D : Configuration F) (hr : 1 ≤ r) :
    F ∈ closure (CrDiffeo.loops r Phase ℝ) :=
  D.A.close hr (D.G.touch D.s D.t D.hs D.ht D.hk D.hj D.product D.left D.cross D.right)

theorem folded_domain (hr : 1 ≤ r) (h : ∀ᶠ f in 𝓝 F, Nonempty (Configuration f)) :
    ∃ U : Set (CrDiffeo r Phase), IsOpen U ∧ F ∈ U ∧
      Coexistence (fun f : U => (f.val : Phase → Phase)) univ := by
  refine ⟨CrDiffeo.domain r Phase ℝ, isOpen_interior, mem_interior_iff_mem_nhds.mpr ?_,
    CrDiffeo.open_of_closure (E := ℝ) hr isOpen_interior interior_subset⟩
  exact h.mono fun _ ⟨D⟩ => D.mem_closure hr

/-- In a fixed transverse parametrization it suffices to test the
three strict signs and the thickness margin at the base map. -/
theorem fixed_frames (hr : 1 ≤ r) (G : CrDiffeo r Phase → MovingGraphs K J p q)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hk : Thick K s) (hj : Thick J t)
    (margin : 1 < ((G F).ratio*s)*t)
    (lo : (G F).value K.lo J.lo < 0) (mid : 0 < (G F).value K.hi J.lo)
    (hi : (G F).value K.hi J.hi < 0)
    (hm : ContinuousAt (fun e => (G e).ratio) F)
    (hc : ∀ x ∈ K.carrier, ∀ y ∈ J.carrier,
      Continuous (fun z : CrDiffeo r Phase × ℝ => (G z.1).gap x y z.2))
    (A : ∀ᶠ f in 𝓝 F, Nonempty (Realization f (G f))) :
    F ∈ CrDiffeo.domain r Phase ℝ := by
  apply mem_interior_iff_mem_nhds.mpr
  have he := MovingGraphs.persistent G s t hs ht hk hj F margin lo mid hi hm hc
  exact (he.and A).mono fun _ ⟨h,⟨B⟩⟩ => B.close hr h

end Fold
end Newhouse
