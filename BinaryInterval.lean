import ParameterInterval
import DynamicalContacts

/-!
# Binary inverse-branch criteria for a Newhouse interval

This module eliminates assumed thickness, label density and continuity
in the labels. The return hypotheses still connect the scalar contacts
to the actual iterates of the supplied family.
-/

noncomputable section
open Set Function Filter Topology ClassicalNewhouse1996
open RussianRescaling2008 LeafTangencies LeafHolonomy DynamicalContacts

namespace Newhouse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ → Phase E → Phase E} {U : Set (Phase E)}

/-- A strict linkage test at one parameter gives an open interval of
residual coexistence provided the controlled returns are available at
height coincidences with two sufficiently long periodic labels. -/
theorem binary_interval {S T : SystemData} (hf : StateC1 F) (ho : IsOpen U)
    (L : LeafChart ℝ (Label S) (Label T)) (N : ℕ)
    (b : BranchBudget S) (e : BranchBudget T)
    (C : ℝ → OrderedLeaves S.presentation.frame)
    (D : ℝ → OrderedLeaves T.presentation.frame)
    (hC : ∀ p (x : Label S), L.height p x = (C p).height x.val)
    (hD : ∀ p (y : Label T), L.stableHeight p y = (D p).height y.val)
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (htrans : ∀ p l, L.difference p l = 0 →
      ∃ (α : ℝ → ℝ) (d : ℝ), Continuous α ∧ α 0 = p ∧ d ≠ 0 ∧
        HasDerivAt (fun t => L.difference (α t) l) d 0)
    (p : ℝ) (c₀ : ContinuousAt (fun q => (C q).height 0) p)
    (c₁ : ContinuousAt (fun q => (C q).height 1) p)
    (d₀ : ContinuousAt (fun q => (D q).height 0) p)
    (d₁ : ContinuousAt (fun q => (D q).height 1) p)
    (hcont : ContinuousAt (DynamicalContacts.product b e C D) p)
    (hprod : 1 < DynamicalContacts.product b e C D p)
    (h₁ : (C p).height 0 < (D p).height 0) (h₂ : (D p).height 0 < (C p).height 1)
    (h₃ : (C p).height 1 < (D p).height 1)
    (hraw : ∀ q (x : Label S) (y : Label T), N < minimalPeriod S.forward x.val →
      N < minimalPeriod T.forward y.val → L.difference q (x,y) = 0 →
      Nonempty (Unfolding F U (fun r => L.difference r (x,y)) q)) :
    ∃ a d : ℝ, a < p ∧ p < d ∧ Coexistence (fun q : Ioo a d => F q.val) U := by
  have hlabel (q : ℝ) : Continuous (L.difference q) := by
    have h₁q : Continuous (L.height q) := by
      rw [show L.height q = fun x => (C q).height x.val from funext (hC q)]
      exact continuousOn_iff_continuous_restrict.mp (C q).height_continuous
    have h₂q : Continuous (L.stableHeight q) := by
      rw [show L.stableHeight q = fun y => (D q).height y.val from funext (hD q)]
      exact continuousOn_iff_continuous_restrict.mp (D q).height_continuous
    exact (h₁q.comp continuous_fst).sub (h₂q.comp continuous_snd)
  have hG := (S.dense_long_periodic N).prod (T.dense_long_periodic N)
  refine newhouse_interval hf ho L _ hG hlabel hparam
    (fun q => (C q).heightChart) (fun q => (D q).heightChart)
    b.thickness e.thickness b.pos e.pos b.thick e.thick ?_ ?_ p
    c₀ c₁ d₀ d₁ hcont hprod h₁ h₂ h₃ htrans ?_
  · rintro q _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,hC q ⟨x,hx⟩⟩
  · rintro q _ ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,hD q ⟨y,hy⟩⟩
  · rintro q ⟨x,y⟩ hxy hz
    exact hraw q x y hxy.1 hxy.2 hz

/-- A concrete equality-case criterion. Given controlled returns at
the indicated countable family of middle-thirds contact parameters,
coexistence holds throughout the parameter interval (−1, 1) in the
residual sense. The hypothesis imposes no returns at either endpoint. -/
theorem middle_thirds_interval (hf : StateC1 F) (ho : IsOpen U) (N : ℕ)
    (hraw : ∀ x y : Label thirds, N < minimalPeriod thirds.forward x.val →
      N < minimalPeriod thirds.forward y.val → x.val - y.val ∈ Ioo (-1 : ℝ) 1 →
      Nonempty (Unfolding F U (fun p => quadratic.difference p (x,y)) (x.val-y.val))) :
    Coexistence (fun q : Ioo (-1 : ℝ) 1 => F q.val) U := by
  have hi : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
  letI : BaireSpace (Ioo (-1 : ℝ) 1) := hi.baireSpace
  let W := {t : Ioo (-1 : ℝ) 1 | t.val ∈ longContacts quadratic N}
  have hd : Dense W := by
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨x,hx⟩
    have hc : x.val ∈ closure (longContacts quadratic N) := by
      rw [quadratic_closure]
      exact ⟨x.property.1.le,x.property.2.le⟩
    obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := mem_closure_iff.mp hc _ (hi.isOpenMap_subtype_val V hV)
      ⟨x,hx,rfl⟩
    exact ⟨q,hq,hq'⟩
  refine coexistence_of_birth (hf.reparametrize continuous_subtype_val) ho W hd ?_
  rintro t ⟨x,y,hx,hy,z,d,he,hz,_,_⟩ V hV ht n
  change x.val + z^2 = y.val + t.val at he
  have h0 : 2*z = 0 := (parabola_derivative x.val z).unique hz
  have hz0 : z = 0 := by linarith
  rw [hz0] at he
  have hcenter : x.val - y.val = t.val := by linarith
  have hzero : quadratic.difference t.val (x,y) = 0 := by
    change x.val + (0:ℝ)^2 - (y.val + t.val) = 0
    linarith
  have hu := hraw x y hx hy (by rw [hcenter]; exact t.property)
  rw [hcenter] at hu
  obtain ⟨D⟩ := hu
  have hc : Continuous (fun p => quadratic.difference p (x,y)) := by
    change Continuous (fun p : ℝ => x.val + (0:ℝ)^2 - (y.val+p))
    fun_prop
  obtain ⟨_,⟨q,hq,rfl⟩,m,hm,hn⟩ := D.birth hc (quadratic_crossing t.val (x,y) hzero)
    _ (hi.isOpenMap_subtype_val V hV) ⟨t,ht,rfl⟩ n
  exact ⟨q,hq,m,hm,hn⟩

end Newhouse
end
