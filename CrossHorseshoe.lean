import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Ring

/-! Coding a cross-form strip system by a contraction of bounded
bi-infinite sequences. Cross-form inequalities must be established
for the actual return map; this is not yet smooth hyperbolicity. -/
namespace CrossHorseshoe
open Function

variable {A B S : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]

abbrev Seq (X : Type*) [MetricSpace X] := BoundedContinuousFunction ℤ X

structure CrossForm (A B S : Type*) [MetricSpace A] [MetricSpace B] where
  stable : S → A × B → A
  unstable : S → A × B → B
  k : NNReal
  strict : k < 1
  stableLip : ∀ s, LipschitzWith k (stable s)
  unstableLip : ∀ s, LipschitzWith k (unstable s)
  D : ℝ
  D_nonneg : 0 ≤ D
  bounded : ∀ x y : A × B, dist x y ≤ D

local instance seq_nonempty (X : Type*) [MetricSpace X] [Nonempty X] : Nonempty (Seq X) :=
  ⟨BoundedContinuousFunction.const ℤ (Classical.choice ‹Nonempty X›)⟩

/-- In the maximum metric a mixed pair inherits the common upper bound. -/
theorem mixed_dist {p q r t : A × B} {δ : ℝ}
    (h : dist p q ≤ δ) (g : dist r t ≤ δ) :
    dist (p.1,r.2) (q.1,t.2) ≤ δ := by
  rw [Prod.dist_eq, max_le_iff] at h g
  rw [Prod.dist_eq]
  exact max_le h.1 g.2

namespace CrossForm
variable (C : CrossForm A B S)

noncomputable def update (s : ℤ → S) (z : Seq (A × B)) : Seq (A × B) :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun i => (C.stable (s (i-1)) ((z (i-1)).1,(z i).2),
               C.unstable (s i) ((z i).1,(z (i+1)).2))) C.D
    (fun _ _ => C.bounded _ _)

@[simp] theorem update_apply (s : ℤ → S) (z : Seq (A × B)) (i : ℤ) :
    C.update s z i = (C.stable (s (i-1)) ((z (i-1)).1,(z i).2),
                C.unstable (s i) ((z i).1,(z (i+1)).2)) := by
  rfl

private theorem cross_dist (z w : Seq (A × B)) (i j : ℤ) :
    dist ((z i).1,(z j).2) ((w i).1,(w j).2) ≤ dist z w := by
  exact mixed_dist
    (BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) i)
    (BoundedContinuousFunction.dist_coe_le_dist (f := z) (g := w) j)

theorem update_contracting (s : ℤ → S) : ContractingWith C.k (C.update s) := by
  refine ⟨C.strict, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro i
  simp only [update_apply, Prod.dist_eq]
  apply max_le
  · exact ((C.stableLip (s (i-1))).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (cross_dist z w (i-1) i) C.k.coe_nonneg)
  · exact ((C.unstableLip (s i)).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (cross_dist z w i (i+1)) C.k.coe_nonneg)

noncomputable def code (s : ℤ → S) : Seq (A × B) :=
  ContractingWith.fixedPoint (C.update s) (C.update_contracting s)

theorem code_fixed (s : ℤ → S) : C.update s (C.code s) = C.code s :=
  (C.update_contracting s).fixedPoint_isFixedPt

theorem unique_code (s : ℤ → S) : ∃! z : Seq (A × B), C.update s z = z := by
  exact ⟨C.code s, C.code_fixed s, fun z hz => (C.update_contracting s).fixedPoint_unique hz⟩

theorem code_equations (s : ℤ → S) (i : ℤ) :
    (C.code s (i+1)).1 = C.stable (s i) ((C.code s i).1,(C.code s (i+1)).2) ∧
    (C.code s i).2 = C.unstable (s i) ((C.code s i).1,(C.code s (i+1)).2) := by
  have h₁ := congrArg (fun z : Seq (A × B) => (z (i+1)).1) (C.code_fixed s)
  have h₂ := congrArg (fun z : Seq (A × B) => (z i).2) (C.code_fixed s)
  change (C.update s (C.code s) (i+1)).1 = (C.code s (i+1)).1 at h₁
  change (C.update s (C.code s) i).2 = (C.code s i).2 at h₂
  simp only [update_apply, add_sub_cancel_right] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem code_orbit (F : A × B → A × B)
    (hgraph : ∀ (s : S) (x : A) (y' : B),
      F (x,C.unstable s (x,y')) = (C.stable s (x,y'),y'))
    (s : ℤ → S) (i : ℤ) : F (C.code s i) = C.code s (i+1) := by
  obtain ⟨hx,hy⟩ := C.code_equations s i
  have he : C.code s i = ((C.code s i).1,C.unstable (s i) ((C.code s i).1,(C.code s (i+1)).2)) := by
    apply Prod.ext
    · rfl
    · exact hy
  calc
    F (C.code s i) = F ((C.code s i).1,C.unstable (s i) ((C.code s i).1,(C.code s (i+1)).2)) := congrArg F he
    _ = _ := by
      rw [hgraph, ← hx]

/-- Uniform continuation estimate for the coded orbits. -/
theorem continuation_bound (C' : CrossForm A B S) (s : ℤ → S) (ε : ℝ)
    (hS : ∀ a z, dist (C.stable a z) (C'.stable a z) ≤ ε)
    (hU : ∀ a z, dist (C.unstable a z) (C'.unstable a z) ≤ ε) :
    dist (C.code s) (C'.code s) ≤ ε/(1-(C.k : ℝ)) := by
  apply (C.update_contracting s).dist_fixedPoint_fixedPoint_of_dist_le'
    (C'.update s) (C.code_fixed s) (C'.code_fixed s)
  intro w
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro i
  simp only [update_apply, Prod.dist_eq]
  exact max_le (hS _ _) (hU _ _)

/-- Agreement on a finite block implies exponentially close central points. -/
def Agrees (s t : ℤ → S) (i : ℤ) (n : ℕ) : Prop :=
  ∀ j : ℤ, i-(n:ℤ)-1 ≤ j → j ≤ i+(n:ℤ) → s j = t j

theorem cylinder_bound (s t : ℤ → S) (n : ℕ) (i : ℤ)
    (h : Agrees s t i n) :
    dist (C.code s i) (C.code t i) ≤ C.D*(C.k : ℝ)^n := by
  induction n generalizing i with
  | zero => simpa using C.bounded (C.code s i) (C.code t i)
  | succ n ih =>
    have hm : Agrees s t (i-1) n := by
      intro j hj hk; exact h j (by omega) (by omega)
    have hc : Agrees s t i n := by
      intro j hj hk; exact h j (by omega) (by omega)
    have hp : Agrees s t (i+1) n := by
      intro j hj hk; exact h j (by omega) (by omega)
    have hs : s (i-1) = t (i-1) := h _ (by omega) (by omega)
    have ht : s i = t i := h _ (by omega) (by omega)
    have h₁ := congrArg (fun z : Seq (A × B) => z i) (C.code_fixed s)
    have h₂ := congrArg (fun z : Seq (A × B) => z i) (C.code_fixed t)
    change C.update s (C.code s) i = C.code s i at h₁
    change C.update t (C.code t) i = C.code t i at h₂
    have hleft : dist ((C.code s (i-1)).1,(C.code s i).2)
        ((C.code t (i-1)).1,(C.code t i).2) ≤ C.D*(C.k:ℝ)^n := by
      exact mixed_dist (ih (i-1) hm) (ih i hc)
    have hright : dist ((C.code s i).1,(C.code s (i+1)).2)
        ((C.code t i).1,(C.code t (i+1)).2) ≤ C.D*(C.k:ℝ)^n := by
      exact mixed_dist (ih i hc) (ih (i+1) hp)
    rw [← h₁, ← h₂]
    simp only [update_apply, Prod.dist_eq, hs, ht]
    apply max_le
    · calc
        _ ≤ (C.k:ℝ)* (C.D*(C.k:ℝ)^n) :=
          ((C.stableLip (t (i-1))).dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left hleft C.k.coe_nonneg)
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ ≤ (C.k:ℝ)* (C.D*(C.k:ℝ)^n) :=
          ((C.unstableLip (t i)).dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left hright C.k.coe_nonneg)
        _ = _ := by rw [pow_succ]; ring

theorem stable_word_bound (s t : ℤ → S)
    (h : ∀ j : ℤ, 0 ≤ j → s j = t j) (n : ℕ) :
    dist (C.code s ((n:ℤ)+1)) (C.code t ((n:ℤ)+1)) ≤ C.D*(C.k:ℝ)^n := by
  apply C.cylinder_bound s t n
  intro j hj _; exact h j (by omega)

theorem unstable_word_bound (s t : ℤ → S)
    (h : ∀ j : ℤ, j ≤ 0 → s j = t j) (n : ℕ) :
    dist (C.code s (-(n:ℤ))) (C.code t (-(n:ℤ))) ≤ C.D*(C.k:ℝ)^n := by
  apply C.cylinder_bound s t n
  intro j _ hj; exact h j (by omega)

end CrossForm

export CrossForm (update update_apply update_contracting code code_fixed unique_code
  code_equations code_orbit continuation_bound Agrees cylinder_bound stable_word_bound
  unstable_word_bound)
end CrossHorseshoe

namespace SymbolicDensity
open Filter Set Topology
variable {S : Type*} [TopologicalSpace S]

/-- A finite central word with a prescribed constant left and right tail. -/
def truncate (a b : S) (s : ℤ → S) (n : ℕ) (i : ℤ) : S :=
  if i < -(n:ℤ) then a else if (n:ℤ) < i then b else s i

def tailWords (a b : S) : Set (ℤ → S) :=
  {s | ∃ n : ℕ, (∀ i : ℤ, i < -(n:ℤ) → s i = a) ∧
                (∀ i : ℤ, (n:ℤ) < i → s i = b)}

theorem truncate_mem (a b : S) (s : ℤ → S) (n : ℕ) :
    truncate a b s n ∈ tailWords a b := by
  refine ⟨n,?_,?_⟩
  · intro i hi; simp [truncate,hi]
  · intro i hi
    have hn : ¬ i < -(n:ℤ) := by omega
    simp [truncate,hn,hi]

theorem truncate_tendsto (a b : S) (s : ℤ → S) :
    Tendsto (truncate a b s) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he : (fun n : ℕ => s i) =ᶠ[atTop] (fun n => truncate a b s n i) := by
    let N := (max i (-i)).toNat
    have hN : i ≤ (N:ℤ) ∧ -(N:ℤ) ≤ i := by
      dsimp [N]
      have h₁ := le_max_left i (-i)
      have h₂ := le_max_right i (-i)
      omega
    filter_upwards [eventually_ge_atTop N] with n hn
    have hl : ¬ i < -(n:ℤ) := by omega
    have hr : ¬ (n:ℤ) < i := by omega
    simp [truncate,hl,hr]
  exact tendsto_const_nhds.congr' he

/-- Dense words asymptotic to any prescribed constant tail on each side. -/
theorem tail_words_dense (a b : S) : Dense (tailWords a b) := by
  intro s
  exact mem_closure_of_tendsto (truncate_tendsto a b s)
    (Eventually.of_forall (truncate_mem a b s))

end SymbolicDensity
