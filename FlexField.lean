import FlexBase

/-! The same secant estimates are used in the two time directions. -/
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe
namespace LinkedHorseshoe.Flex

abbrev Pt := I × I
abbrev Op := Plane →L[ℝ] Plane
def pt (z : Pt) : Plane := (z.1.val,z.2.val)
def src (C : System) (b : Bool) (z : Pt) : Plane := (z.1.val, (C.unstable b z).val)
def dst (C : System) (b : Bool) (z : Pt) : Plane := ((C.stable b z).val,z.2.val)

structure Field (C : System) where
  M : Bool → Pt → Pt → Op
  d : ℝ
  g : ℝ
  hd : d ∈ Icc (3/10:ℝ) (2/5)
  hg : g ∈ Icc (5/2:ℝ) 3
  sm : (C.k : ℝ) ≤ 1/2
  bound : ∀ b a z, ‖M b a z - QuadraticBirth.diagonal d g‖ ≤ 1/5000
  lip : ∀ b a z a' z', ‖M b a z - M b a' z'‖ ≤
    1/5000 * max (dist a a') (dist z z')
  move : ∀ b a z, M b a z (src C b a - src C b z) = dst C b a - dst C b z

variable {C : System}
def mixed (C : System) (s : ℕ → Bool) (a : I) (i : ℕ) : Pt :=
  ((C.forwardCode s a i).1,(C.forwardCode s a (i+1)).2)
abbrev leaf (C : System) (s : ℕ → Bool) (a : I) := (C.stableLeaf s a).val

theorem pt_dist (z w : Pt) : dist (pt z) (pt w) = dist z w := rfl
theorem in_mixed (C : System) (s : ℕ → Bool) (a : I) (i : ℕ) :
    src C (s i) (mixed C s a i) = pt (C.forwardCode s a i) :=
  Prod.ext rfl (congrArg Subtype.val (C.forward_equations s a i).2.symm)
theorem out_mixed (C : System) (s : ℕ → Bool) (a : I) (i : ℕ) :
    dst C (s i) (mixed C s a i) = pt (C.forwardCode s a (i+1)) :=
  Prod.ext (congrArg Subtype.val (C.forward_equations s a i).1.symm) rfl
theorem src_dist (C : System) (b : Bool) (z w : Pt) :
    dist (src C b z) (src C b w) ≤ dist z w := by
  rw [Prod.dist_eq]
  have h := (C.unstableLip b).dist_le_mul z w
  refine max_le (le_max_left _ _) (h.trans ?_)
  exact mul_le_of_le_one_left dist_nonneg (by exact_mod_cast C.strict.le)

end LinkedHorseshoe.Flex
