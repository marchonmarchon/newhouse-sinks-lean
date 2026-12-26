import SmoothFixedPoint

/-! Nonlinear inclination on a cross-form strip. Motivated by GTS 2008,
Lemma 7, (2.5)--(2.7), and the connecting disks of GTS 1993, Fig. 1.

This derives the image of an incoming transverse graph by solving for
its actual entry coordinate. No exact linearization is used. The bounds
are on the local cross form, not on the forward iterate (whose unstable
Lipschitz constant diverges). Globally defined Lipschitz extensions are
used for the fixed point; the itinerary is required only on the original
box. The lemma does not itself construct such a box or the two global
heteroclinic excursions.
-/
open Set Function
namespace RussianDiskTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {P : Type*} [MetricSpace P]

/-- `p` may encode both outgoing unstable coordinate and family parameter.
A is the outgoing stable coordinate and B the incoming unstable coordinate.
The incoming transverse disk is x = h(p,y). -/
structure CrossDisk (P E : Type*) [MetricSpace P] [NormedAddCommGroup E] where
  A : P → E → E
  B : P → E → ℝ
  h : P → ℝ → E
  a : NNReal
  b : NNReal
  l : NNReal
  A_lip : ∀ p, LipschitzWith a (A p)
  B_lip : ∀ p, LipschitzWith b (B p)
  h_lip : ∀ p, LipschitzWith l (h p)
  small : l*b < 1

namespace CrossDisk
variable (C : CrossDisk P E)

def entryUpdate (p : P) (x : E) : E := C.h p (C.B p x)

theorem entry_contracts (p : P) : ContractingWith (C.l*C.b) (C.entryUpdate p) := by
  refine ⟨C.small, LipschitzWith.of_dist_le_mul ?_⟩
  intro x z
  calc
    dist (C.entryUpdate p x) (C.entryUpdate p z) ≤ (C.l:ℝ)*dist (C.B p x) (C.B p z) :=
      (C.h_lip p).dist_le_mul _ _
    _ ≤ (C.l:ℝ)*((C.b:ℝ)*dist x z) :=
      mul_le_mul_of_nonneg_left ((C.B_lip p).dist_le_mul x z) C.l.coe_nonneg
    _ = ((C.l*C.b:NNReal):ℝ)*dist x z := by push_cast; ring

noncomputable def entry (p : P) : E :=
  ContractingWith.fixedPoint (C.entryUpdate p) (C.entry_contracts p)

theorem entry_eq (p : P) : C.entry p = C.h p (C.B p (C.entry p)) :=
  (C.entry_contracts p).fixedPoint_isFixedPt.symm

theorem entry_unique (p : P) (x : E) (hx : x = C.h p (C.B p x)) : x = C.entry p := by
  exact (C.entry_contracts p).fixedPoint_unique hx.symm

noncomputable def outgoing (p : P) : E := C.A p (C.entry p)

/-- The fixed point remains in the stable part of the strip if the incoming
transverse graph lies there. -/
theorem entry_bound (p : P) (R : ℝ) (hh : ∀ y, ‖C.h p y‖ ≤ R) :
    ‖C.entry p‖ ≤ R := by
  rw [C.entry_eq p]
  exact hh _

/-- Position estimate for the image relative to the local unstable axis. -/
theorem outgoing_bound (p : P) (R e : ℝ) (hh : ∀ y, ‖C.h p y‖ ≤ R)
    (hA : ∀ x, ‖x‖ ≤ R → ‖C.A p x‖ ≤ e) : ‖C.outgoing p‖ ≤ e :=
  hA _ (C.entry_bound p R hh)

/-- Stability of the implicit entry point under simultaneous variation of
parameter and exit coordinate. These are bounds at a *fixed* stable input;
the division by 1-l*b accounts for variation of the actual entry. -/
theorem entry_parameter_bound (p q : P) (bP hP : ℝ)
    (hB : ∀ x, dist (C.B p x) (C.B q x) ≤ bP*dist p q)
    (hh : ∀ y, dist (C.h p y) (C.h q y) ≤ hP*dist p q) :
    (1-((C.l*C.b:NNReal):ℝ))*dist (C.entry p) (C.entry q) ≤
      ((C.l:ℝ)*bP+hP)*dist p q := by
  have h0 := ((C.entry_contracts p).2).dist_le_mul (C.entry p) (C.entry q)
  have h1 : dist (C.entryUpdate p (C.entry q)) (C.entryUpdate q (C.entry q)) ≤
      ((C.l:ℝ)*bP+hP)*dist p q := by
    let x := C.entry q
    change dist (C.h p (C.B p x)) (C.h q (C.B q x)) ≤ _
    calc
      _ ≤ dist (C.h p (C.B p x)) (C.h p (C.B q x)) +
          dist (C.h p (C.B q x)) (C.h q (C.B q x)) := dist_triangle _ _ _
      _ ≤ (C.l:ℝ)*(bP*dist p q)+hP*dist p q :=
        add_le_add (((C.h_lip p).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (hB x) C.l.coe_nonneg)) (hh _)
      _ = _ := by ring
  have hp : C.entryUpdate p (C.entry p) = C.entry p := (C.entry_eq p).symm
  have hq : C.entryUpdate q (C.entry q) = C.entry q := (C.entry_eq q).symm
  rw [hp] at h0
  rw [hq] at h1
  have ht := dist_triangle (C.entry p) (C.entryUpdate p (C.entry q)) (C.entry q)
  linarith only [h0,h1,ht]

/-- Uniform inclination estimate for the graph in the exit chart. A small
A_lip and small fixed-input parameter variation of A imply a small slope,
even if the incoming graph has a non-small parameter derivative. -/
theorem outgoing_parameter_bound (p q : P) (bP hP aP : ℝ)
    (hB : ∀ x, dist (C.B p x) (C.B q x) ≤ bP*dist p q)
    (hh : ∀ y, dist (C.h p y) (C.h q y) ≤ hP*dist p q)
    (hA : ∀ x, dist (C.A p x) (C.A q x) ≤ aP*dist p q) :
    dist (C.outgoing p) (C.outgoing q) ≤
      ((C.a:ℝ)*(((C.l:ℝ)*bP+hP)/(1-((C.l*C.b:NNReal):ℝ)))+aP)*dist p q := by
  have hk : ((C.l*C.b:NNReal):ℝ) < 1 := by exact_mod_cast C.small
  have hd : 0 < 1-((C.l*C.b:NNReal):ℝ) := by linarith
  have he := C.entry_parameter_bound p q bP hP hB hh
  have he' : dist (C.entry p) (C.entry q) ≤
      (((C.l:ℝ)*bP+hP)/(1-((C.l*C.b:NNReal):ℝ)))*dist p q := by
    have h : dist (C.entry p) (C.entry q) ≤
        (((C.l:ℝ)*bP+hP)*dist p q)/(1-((C.l*C.b:NNReal):ℝ)) :=
      (le_div_iff₀ hd).mpr (by
        calc
          _ = (1-((C.l*C.b:NNReal):ℝ))*dist (C.entry p) (C.entry q) := mul_comm _ _
          _ ≤ _ := he)
    calc
      _ ≤ (((C.l:ℝ)*bP+hP)*dist p q)/(1-((C.l*C.b:NNReal):ℝ)) := h
      _ = _ := by ring
  calc
    dist (C.outgoing p) (C.outgoing q) ≤
        dist (C.A p (C.entry p)) (C.A p (C.entry q)) +
        dist (C.A p (C.entry q)) (C.A q (C.entry q)) := dist_triangle _ _ _
    _ ≤ (C.a:ℝ)*((((C.l:ℝ)*bP+hP)/(1-((C.l*C.b:NNReal):ℝ)))*dist p q)+aP*dist p q :=
      add_le_add (((C.A_lip p).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left he' C.a.coe_nonneg)) (hA _)
    _ = _ := by ring

/-- Transport refers to a genuine orbit segment of f, not just to the
cross-form algebra. p supplies the parameter and the desired exit y.
The globally extended A/B need agree with the local iterate only for
‖x‖ ≤ R and p in the chosen exit/parameter domain. -/
theorem actual_disk_transport (f : P → E × ℝ → E × ℝ) (n : ℕ)
    (exit : P → ℝ) (D : Set P) (p : P) (hp : p ∈ D) (R : ℝ)
    (hh : ∀ y, ‖C.h p y‖ ≤ R)
    (hcross : ∀ q ∈ D, ∀ x, ‖x‖ ≤ R →
      ((f q)^[n]) (x,C.B q x) = (C.A q x,exit q)) :
    ∃ z : E × ℝ, z.1 = C.h p z.2 ∧ z.2 = C.B p z.1 ∧ ‖z.1‖ ≤ R ∧
      ((f p)^[n]) z = (C.outgoing p,exit p) := by
  refine ⟨(C.entry p,C.B p (C.entry p)), C.entry_eq p,rfl,C.entry_bound p R hh,?_⟩
  exact hcross p hp _ (C.entry_bound p R hh)

end CrossDisk
export CrossDisk (entryUpdate entry_contracts entry entry_eq entry_unique outgoing entry_bound
  outgoing_bound entry_parameter_bound outgoing_parameter_bound actual_disk_transport)
end RussianDiskTransport

namespace RussianDiskTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Parameter derivative of the transported graph, using the actual joint
cross-map derivative along a scalar parameter path. In applications the
path may vary exit coordinate, gain, or both. The entry derivative is
solved by a contraction; it is not assumed. -/
theorem differentiable_transport (C : CrossDisk ℝ E) (p : ℝ)
    (L K : (ℝ × E) →L[ℝ] E)
    (hL : HasFDerivAt (fun z : ℝ × E => C.entryUpdate z.1 z.2) L (p,C.entry p))
    (hK : HasFDerivAt (fun z : ℝ × E => C.A z.1 z.2) K (p,C.entry p))
    (hsmall : ∀ v : E, ‖L (0,v)‖ ≤ ((C.l*C.b:NNReal):ℝ)*‖v‖)
    (a : ℝ) (ha : 0 ≤ a) (hKa : ∀ v : E, ‖K (0,v)‖ ≤ a*‖v‖) :
    ∃ v w : E, HasDerivAt C.entry v p ∧ HasDerivAt C.outgoing w p ∧
      L (1,v)=v ∧ w=K (1,v) ∧
      (1-((C.l*C.b:NNReal):ℝ))*‖v‖ ≤ ‖L (1,0)‖ ∧
      ‖w‖ ≤ ‖K (1,0)‖+a*‖v‖ := by
  obtain ⟨v,hv,hfix,hbound⟩ := SmoothFixedPoint.differentiable_fixed_point
    (fun z : ℝ × E => C.entryUpdate z.1 z.2) C.entry (C.l*C.b) C.small
    (fun t => (C.entry_contracts t).2) (fun t => (C.entry_eq t).symm) p L hL hsmall
  have hcurve : HasDerivAt (fun t : ℝ => (t,C.entry t)) (1,v) p :=
    (hasDerivAt_id p).prodMk hv
  have hout : HasDerivAt C.outgoing (K (1,v)) p := by
    exact hK.comp_hasDerivAt p hcurve
  refine ⟨v,K (1,v),hv,hout,hfix,rfl,hbound,?_⟩
  have he : ((1:ℝ),v) = (1,0)+(0,v) := by ext <;> simp
  rw [he,map_add]
  exact (norm_add_le _ _).trans (add_le_add_right (hKa v) _)

end RussianDiskTransport

