import ModelPassage
import SaddleClosing
import DiffeoTopology
import ParameterInterval

/-! # Sink creation in the topology on maps

An orbit leaves the saddle in the local unstable axis, lands in the
local stable axis after k iterates of the physical map, and the transported
unstable tangent lies in the stable tangent space there. All modifications
are made in physical coordinates. The chart need only be C¹.
-/
noncomputable section
open Filter Topology Function ClassicalNewhouse1996 Set Metric LocalPerturbation
namespace Newhouse
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ChartLoop (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → X) where
  g : E × ℝ → E × ℝ
  C : LocalModel f g
  H : SaddleBlock g
  a : E
  v : ℝ
  k : ℕ
  ha : ‖a‖ ≤ 1
  hv : ‖v‖ ≤ 1
  off : a ≠ 0
  pos : 0 < k
  lands : f^[k] (C.put (0,v)) = C.put (a,0)
  tangency : (fderiv ℝ C.get (C.put (a,0)) (fderiv ℝ (f^[k]) (C.put (0,v))
    (fderiv ℝ C.put (0,v) (0,1)))).2 = 0

namespace ChartLoop
variable {f : X → X} (D : ChartLoop E f)

lemma stable (j : ℕ) :
    ‖D.g^[j] (D.a,0)‖ ≤ 1 ∧ (D.g^[j] (D.a,0)).2 = 0 ∧
    ‖(D.g^[j] (D.a,0)).1‖ ≤ ‖D.a‖ := by
  induction j with
  | zero => simp [Prod.norm_def,D.ha]
  | succ j ih =>
    rw [iterate_succ_apply']
    have hb := (D.H.axes ih.1).1.trans
      (mul_le_of_le_one_left (norm_nonneg _) D.H.hl.le)
    have hz : (D.g (D.g^[j] (D.a,0))).2 = 0 := by
      have hp : D.g^[j] (D.a,0) = ((D.g^[j] (D.a,0)).1, 0) := Prod.ext rfl ih.2.1
      rw [hp]
      exact D.H.yaxis _ (ih.2.2.trans D.ha)
    refine ⟨?_,hz,hb.trans ih.2.2⟩
    rw [Prod.norm_def,hz,norm_zero]
    exact max_le ((hb.trans ih.2.2).trans D.ha) zero_le_one

theorem misses (j : ℕ) (hj : j < D.k) :
    f^[j] (D.C.put (0,D.v)) ≠ D.C.put (D.a,0) := by
  intro he
  have h : f^[D.k-j] (D.C.put (D.a,0)) = D.C.put (D.a,0) := by
    rw [← he, ← iterate_add_apply, Nat.sub_add_cancel hj.le,D.lands,he]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show D.k-j ≠ 0 by omega)
  rw [hi,(D.C.germ D.H.diff _ (i+1) (fun t _ => (D.stable t).1)).1.self_of_nhds] at h
  have h' := congrArg D.C.get h
  have hz : ‖(D.a,(0:ℝ))‖ ≤ 1 := (D.stable 0).1
  rw [D.C.undo (D.stable (i+1)).1,D.C.undo hz,iterate_succ_apply'] at h'
  have hl := (D.H.axes (D.stable i).1).1.trans
    (mul_le_mul_of_nonneg_left (D.stable i).2.2 D.H.hs)
  rw [h'] at hl
  exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_pos_iff.mpr D.off) D.H.hl)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
  {r : ℕ} {F : CrDiffeo r X} (A : ChartLoop E F)

theorem closing_sequence (hr : 1 ≤ r) :
    ∃ (G : ℕ → CrDiffeo r X) (x : ℕ → X),
      Tendsto G atTop (𝓝 F) ∧ Tendsto x atTop (𝓝 (A.C.put (A.a,0))) ∧
      ∀ᶠ n in atTop, LocalSink univ (G n) (x n) ∧
        minimalPeriod (G n) (x n) = n+A.k := by
  obtain ⟨P,hP⟩ := A.H.passage_with_box A.a A.v A.ha A.hv A.off
  have hq : ‖(A.a,(0:ℝ))‖ ≤ 1 := (A.stable 0).1
  have hw : ‖((0:E),A.v)‖ ≤ 1 := by simpa [Prod.norm_def] using A.hv
  obtain ⟨R⟩ := A.C.physical A.H.diff hq hw P hP
  have h₁ : ContDiff ℝ 1 F.homeo := F.regular.of_le (by exact_mod_cast hr)
  have h₂ : ContDiff ℝ 1 F.homeo.symm := F.inverse_regular.of_le (by exact_mod_cast hr)
  obtain ⟨χ,b,hb,hs⟩ := Passage.closing (f := F.homeo) R h₁ h₂ A.pos A.lands A.misses A.tangency
  refine ⟨fun n => CrDiffeo.perturb χ F (b n),R.x,
    (CrDiffeo.tendsto_perturb χ F).comp hb,R.entry,?_⟩
  filter_upwards [hs,hb.eventually (CrDiffeo.eventually_perturb χ F)] with n hn he
  rw [he]
  exact hn

end ChartLoop
end Newhouse
