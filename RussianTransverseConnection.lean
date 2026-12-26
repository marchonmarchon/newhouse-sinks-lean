import RussianDiskTransport

/-! Covering/transversality step for the two connecting disks in the
one-unstable-dimensional case of the 1993 construction. The actual
incoming graph and target graph must be located on the indicated
invariant manifolds. This module proves intersection from checkable
height and slope bounds, not from an assumed intersection.
-/
open Set Function RussianDiskTransport
namespace RussianTransverseConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Cross an outgoing unstable graph x=g(y) with a stable target graph
 y=s(x). A global Lipschitz extension of s is required, with range inside
 the exit interval. The intersection lies in that interval, and is unique.
 In particular a claim of a transverse intersection cannot be substituted
 for an actual covering and slope check. -/
theorem graph_crossing (g : ℝ → E) (s : E → ℝ) (k l : NNReal)
    (hg : LipschitzWith k g) (hs : LipschitzWith l s) (hkl : l*k < 1)
    (lo hi : ℝ) (hrange : ∀ x, s x ∈ Icc lo hi) :
    ∃! y : ℝ, y ∈ Icc lo hi ∧ s (g y)=y := by
  let T : ℝ → ℝ := fun y => s (g y)
  have hc : ContractingWith (l*k) T := by
    refine ⟨hkl,LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    calc
      dist (T a) (T b) ≤ (l:ℝ)*dist (g a) (g b) := hs.dist_le_mul _ _
      _ ≤ (l:ℝ)*((k:ℝ)*dist a b) :=
        mul_le_mul_of_nonneg_left (hg.dist_le_mul a b) l.coe_nonneg
      _ = ((l*k:NNReal):ℝ)*dist a b := by push_cast; ring
  let y := ContractingWith.fixedPoint T hc
  have hy : T y=y := hc.fixedPoint_isFixedPt
  refine ⟨y,⟨?_,hy⟩,?_⟩
  · rw [← hy]; exact hrange (g y)
  · intro z hz
    exact hc.fixedPoint_unique hz.2

/-- Local covering version: no global range assumption for the target.
The endpoints lie strictly on opposite sides of the target stable graph.
The argument only uses continuity on the actual exit interval. -/
theorem local_graph_crossing (g : ℝ → E) (s : E → ℝ) (lo hi : ℝ)
    (hab : lo < hi) (hc : ContinuousOn (fun y => s (g y)) (Icc lo hi))
    (hlo : lo < s (g lo)) (hhi : s (g hi) < hi) :
    ∃ y ∈ Ioo lo hi, s (g y)=y := by
  let D : ℝ → ℝ := fun y => y-s (g y)
  have hd : ContinuousOn D (Icc lo hi) := continuous_id.continuousOn.sub hc
  have hl : D lo < 0 := by dsimp [D]; linarith
  have hh : 0 < D hi := by dsimp [D]; linarith
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc hab.le hd
    (show (0:ℝ) ∈ Icc (D lo) (D hi) from ⟨hl.le,hh.le⟩)
  have hleft : lo < y := by
    by_contra hn
    have he : y=lo := le_antisymm (le_of_not_gt hn) hy.1
    rw [he] at hzero
    linarith
  have hright : y < hi := by
    by_contra hn
    have he : y=hi := le_antisymm hy.2 (le_of_not_gt hn)
    rw [he] at hzero
    linarith
  refine ⟨y,⟨hleft,hright⟩,?_⟩
  dsimp [D] at hzero
  linarith

/-- The graph covering criterion yields an actual connection from the
incoming disk into the target graph. Membership in the two invariant
manifolds follows when the supplied graphs are contained in them. -/
theorem actual_connection (C : CrossDisk ℝ E) (f : E × ℝ → E × ℝ)
    (n : ℕ) (s : E → ℝ) (k l : NNReal)
    (hg : LipschitzWith k C.outgoing) (hs : LipschitzWith l s) (hkl : l*k < 1)
    (lo hi R : ℝ) (hrange : ∀ x, s x ∈ Icc lo hi)
    (hh : ∀ y ∈ Icc lo hi, ∀ v, ‖C.h y v‖ ≤ R)
    (hcross : ∀ y ∈ Icc lo hi, ∀ x, ‖x‖ ≤ R →
      (f^[n]) (x,C.B y x) = (C.A y x,y))
    (Wu Ws : Set (E × ℝ))
    (hu : ∀ y ∈ Icc lo hi, ∀ x, ‖x‖ ≤ R →
      (C.h y (C.B y x),C.B y x) ∈ Wu)
    (hst : ∀ x, (x,s x) ∈ Ws) :
    ∃ z ∈ Wu, (f^[n]) z ∈ Ws := by
  obtain ⟨y,⟨hy,hfix⟩,_⟩ := graph_crossing C.outgoing s k l hg hs hkl lo hi hrange
  obtain ⟨z,hz,hB,hR,hiter⟩ := C.actual_disk_transport (fun _ => f) n id (Icc lo hi) y hy R
    (hh y hy) (by intro q hq x hx; exact hcross q hq x hx)
  refine ⟨z,?_,?_⟩
  · have he : z = (C.h y z.2,z.2) := Prod.ext hz rfl
    have hmem := hu y hy z.1 hR
    rw [← hB] at hmem
    rw [he]
    exact hmem
  · rw [hiter]
    change (C.outgoing y,y) ∈ Ws
    have he : (C.outgoing y,y) = (C.outgoing y,s (C.outgoing y)) := Prod.ext rfl hfix.symm
    rw [he]
    exact hst _

/-- At an actual intersection, the crossing is transverse if the
product of the derivative bounds is <1. In the scalar exit chart
this means the derivative of y-s(g(y)) is strictly positive. -/
theorem graph_transverse (g : ℝ → E) (s : E → ℝ) (y : ℝ)
    (v : E) (L : E →L[ℝ] ℝ) (hg : HasDerivAt g v y)
    (hs : HasFDerivAt s L (g y)) (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hv : ‖v‖ ≤ k) (hL : ∀ w, ‖L w‖ ≤ l*‖w‖) (hkl : l*k < 1) :
    HasDerivAt (fun t => t-s (g t)) (1-L v) y ∧ 0 < 1-L v := by
  constructor
  · exact (hasDerivAt_id y).sub (hs.comp_hasDerivAt y hg)
  · have h := (hL v).trans (mul_le_mul_of_nonneg_left hv hl)
    have h' : L v ≤ ‖L v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    linarith

end RussianTransverseConnection

