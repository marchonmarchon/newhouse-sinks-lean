import GraphError
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Newhouse.Graph Metric
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}
    {g : Plane → Y} {G : CrDiffeo 1 Plane}


theorem graph_jets (H : Bounds F A L ε) (hg : Admissible g)
    (he : ∀ x, F (x,g x) = (G x,g (G x)))
    (hA : EqOn (⇑A) (⇑(base 2)) (closedBall 0 3)) (hε : ε ≤ 1/1000000) :
    JetBounds G (1/100000) := by
  have hs (b : Bool) {z} (hz : z ∈ slab b) :
      (⇑A) =ᶠ[𝓝 z] stripModel b := by
    have hz' : z ∈ ball (0 : Plane) 3 := by
      rw [mem_ball, dist_zero_right, Prod.norm_def,max_lt_iff, Real.norm_eq_abs,
        Real.norm_eq_abs,abs_lt,abs_lt]
      obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
      cases b <;> norm_num [foot] at hy hy' <;> constructor <;> constructor <;> linarith
    exact (show (⇑A) =ᶠ[𝓝 z] ⇑(base 2) from
      Filter.Eventually.mono (isOpen_ball.mem_nhds hz')
        fun _ hx => hA (ball_subset_closedBall hx)).trans (slab_germ 2 b hz)
  have ht {z} (hz : z ∈ gateBox) : (⇑A) =ᶠ[𝓝 z] gateModel := by
    have hz' : z ∈ ball (0 : Plane) 3 := by
      rw [mem_ball, dist_zero_right, Prod.norm_def,max_lt_iff, Real.norm_eq_abs,
        Real.norm_eq_abs,abs_lt,abs_lt]
      obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
      constructor <;> constructor <;> linarith
    exact (show (⇑A) =ᶠ[𝓝 z] ⇑(base 2) from
      Filter.Eventually.mono (isOpen_ball.mem_nhds hz')
        fun _ hx => hA (ball_subset_closedBall hx)).trans (gate_germ 2 hz)
  obtain ⟨h0,h1,h2⟩ := graph_error H hg he
  have hh : ε < 1/100000 := by linarith
  have hd (b : Bool) {z} (hz : z ∈ slab b) :=
    (hs b hz).fderiv_eq.trans (strip_deriv b z).fderiv
  constructor
  · intro b z hz
    rw [← (hs b hz).self_of_nhds]
    exact (h0 _).trans_lt hh
  · intro b z hz
    rw [← hd b hz]
    exact (h1 _).trans_lt hh
  · intro b x y hx hy
    have h := h2 x y
    rw [hd b hx,hd b hy,sub_sub_sub_cancel_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro z hz
    rw [← (ht hz).self_of_nhds]
    exact (h0 _).trans_lt hh
  · intro z hz
    rw [← (ht hz).fderiv_eq]
    exact (h1 _).trans_lt hh


end LinkedHorseshoe.Flex
