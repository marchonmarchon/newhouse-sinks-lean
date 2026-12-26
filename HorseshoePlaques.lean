import DynamicalContacts
import QuadraticContact

/-!
# Exact invariant plaques of a two-sided horseshoe

The sole dynamical input is a pair of strip identities. We derive invariance,
exponential tracking of each plaque, and convergence to the same saddle for
the dense family of eventually-zero addresses. The proof applies in either
time direction by changing the order of the coordinates.
-/
noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor

abbrev K (S : System) := S.presentation.limitSet
abbrev ends (S : System) : Set ℝ := {x | ∃ w, S.toBranches.word w 0 = x}

theorem zero_K (S : System) : 0 ∈ K S := S.presentation.frame.lo_mem

theorem within {S : System} {x : ℝ} (hx : x ∈ K S) : x ∈ I :=
  S.presentation.frame.bounded hx

theorem ends_dense {S : System} {x : ℝ} (hx : x ∈ K S) : x ∈ closure (ends S) := by
  refine mem_closure_iff.mpr ?_
  intro U hU hu
  obtain ⟨n,p,hp,hsub⟩ := S.presentation.small_box S.vanishing_mesh hx (hU.mem_nhds hu)
  obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
  exact ⟨_, hsub (S.word_in_cylinder w zero_mem), w,rfl⟩

theorem word_mem {S : System} {x : ℝ} (hx : x ∈ K S) (w : List Bool) :
    S.toBranches.word w x ∈ K S :=
  mem_iInter.mpr fun n =>
    S.presentation.stage_nested (show n ≤ w.length+n by omega)
      (S.word_stage w n (mem_iInter.mp hx n))

theorem decode {S : System} {x : ℝ} (hx : x ∈ K S) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ ∃ z ∈ I, S.toBranches.word w z = x := by
  obtain ⟨p,hp,hxp⟩ := (S.presentation.mem_stage n x).mp (mem_iInter.mp hx n)
  obtain ⟨w,hw,rfl⟩ := (S.mem_level n p).mp hp
  have hc : ContinuousOn (S.toBranches.word w) I :=
    fun z hz => (S.toBranches.word_deriv w hz).continuousAt.continuousWithinAt
  exact ⟨w,hw, intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc hxp⟩

theorem uncons {S : System} {x : ℝ} (hx : x ∈ K S) :
    ∃ b, ∃ z ∈ K S, S.toBranches.f b z = x := by
  have h (n : ℕ) : S.forward x ∈ S.presentation.stage n ∧
      ∃ b, S.toBranches.f b (S.forward x) = x := by
    obtain ⟨w,hw,z,hz,he⟩ := decode hx (n+1)
    cases w with
    | nil => simp at hw
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at hw
      rw [← he,Branches.word,S.forward_branch b (S.toBranches.word_maps w hz)]
      exact ⟨(S.presentation.mem_stage n _).mpr
        ⟨_,(S.mem_level n _).mpr ⟨w,hw,rfl⟩,S.word_in_cylinder w hz⟩,b,rfl⟩
  obtain ⟨b,hb⟩ := (h 0).2
  exact ⟨b,_,mem_iInter.mpr fun n => (h n).1,hb⟩

structure Plaques (F : Plane → Plane) (C : ℝ → ℝ → Plane) (S T : System) : Prop where
  isom : ∀ x y z, dist (C x z) (C y z) = dist x y
  origin : C 0 0 = 0
  strip : ∀ b x y, x ∈ I → y ∈ I →
    F (C x (T.toBranches.f b y)) = C (S.toBranches.f b x) y

def follows (F : Plane → Plane) (p q : Plane) : Prop :=
  Tendsto (fun n : ℕ => dist (F^[n] p) (F^[n] q)) atTop (𝓝 0)

namespace Plaques
variable {F : Plane → Plane} {C : ℝ → ℝ → Plane} {S T : System} (P : Plaques F C S T)
include P

theorem invariant {x y : ℝ} (hx : x ∈ K S) (hy : y ∈ K T) :
    ∃ u ∈ K S, ∃ v ∈ K T, F (C x y) = C u v := by
  obtain ⟨b,v,hv,rfl⟩ := uncons hy
  exact ⟨_,word_mem hx [b],_,hv,P.strip b x v (within hx) (within hv)⟩

theorem fixed : F 0 = 0 := by
  have h := P.strip false 0 0 zero_mem zero_mem
  rwa [S.left_zero,T.left_zero,P.origin] at h

theorem estimate (w : List Bool) {x x' y : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ I) :
    dist (F^[w.length] (C x (T.toBranches.word w y)))
      (F^[w.length] (C x' (T.toBranches.word w y))) ≤
      S.toBranches.ρ^w.length * dist x x' := by
  induction w generalizing x x' with
  | nil => simp [P.isom]
  | cons b w ih =>
    rw [List.length_cons,Branches.word,iterate_succ_apply,iterate_succ_apply,
      P.strip b _ _ hx (T.toBranches.word_maps w hy),
      P.strip b _ _ hx' (T.toBranches.word_maps w hy),pow_succ,mul_assoc]
    refine (ih (S.toBranches.maps b hx) (S.toBranches.maps b hx')).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg S.toBranches.ρ_pos.le _))
    simpa only [Real.dist_eq,List.length_cons,List.length_nil,zero_add,pow_one,Branches.word]
      using S.toBranches.word_contract [b] hx hx'

theorem tracks {x y : ℝ} (hx : x ∈ I) (hy : y ∈ K T) :
    follows F (C x y) (C 0 y) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    S.toBranches.ρ_pos.le S.toBranches.ρ_lt).mul_const (dist x 0)
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  obtain ⟨w,rfl,z,hz,rfl⟩ := decode hy n
  exact P.estimate w hx zero_mem hz

theorem tail (w : List Bool) {x : ℝ} (hx : x ∈ I) :
    Tendsto (fun n : ℕ => F^[n] (C x (T.toBranches.word w 0))) atTop (𝓝 0) := by
  induction w generalizing x with
  | nil =>
    have hf : IsFixedPt F 0 := P.fixed
    have h := P.tracks hx (zero_K T)
    unfold follows at h
    rw [P.origin] at h
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [fun n => (hf.iterate n).eq, Branches.word] using h
  | cons b w ih =>
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [iterate_succ_apply,Branches.word,
      P.strip b _ _ hx (T.toBranches.word_maps w zero_mem)]
    exact ih (S.toBranches.maps b hx)

end Plaques

def swap (x y : ℝ) : Plane := (y,x)

theorem reverse {F : Plane ≃ Plane} {S T : System} (h : Plaques F Prod.mk S T) :
    Plaques F.symm swap T S where
  isom x y z := by simp [swap,Prod.dist_eq]
  origin := rfl
  strip b x y hx hy := F.symm_apply_eq.mpr (h.strip b y x hy hx).symm

end LinkedHorseshoe
