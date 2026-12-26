import LinkedLoops
import LeafTransport
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe
namespace LinkedHorseshoe.Flex

def P := Icc (-1/10000:ℝ) (1+1/10000)
abbrev I := ↥P
instance : Nonempty I := ⟨⟨0, by constructor <;> norm_num⟩⟩
instance : CompleteSpace I := isClosed_Icc.completeSpace_coe

def foot (b : Bool) : ℝ := if b then 3/5 else 0
def side (b : Bool) : ℝ := if b then 2/3 else 0
def slab (b : Bool) : Set Plane :=
  P ×ˢ Icc (foot b - 1/1000) (foot b + 2/5 + 1/1000)
def gateBox : Set Plane := P ×ˢ Icc (45/100:ℝ) (55/100)
def gateModel (z : Plane) : Plane :=
  (1/2-5/6*(z.2-1/2),z.1-1/2+(5/6*(z.2-1/2))^2)

abbrev System := CrossForm I I Bool
structure Good {r : ℕ} (F : CrDiffeo r Plane) where
  C : System
  small : (C.k : ℝ) ≤ 1/2
  left : ∀ b (x y : I), |(C.stable b (x,y)).val - (side b+1/3*x.val)| ≤ 1/100000
  right : ∀ b (x y : I), |(C.unstable b (x,y)).val - (foot b+2/5*y.val)| ≤ 1/100000
  graph : ∀ b (x y : I), F (x.val,(C.unstable b (x,y)).val) = ((C.stable b (x,y)).val,y.val)
  first : ∀ b z, z ∈ slab b →
    ‖fderiv ℝ (⇑F) z - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000
  second : ∀ b x y, x ∈ slab b → y ∈ slab b →
    ‖fderiv ℝ (⇑F) x - fderiv ℝ (⇑F) y‖ ≤ 1/100000 * ‖x-y‖
  gate0 : ∀ z ∈ gateBox, ‖F z - gateModel z‖ ≤ 1/100000
  gate1 : ∀ z ∈ gateBox, ‖fderiv ℝ (⇑F) z - fderiv ℝ gateModel z‖ ≤ 1/100000

end LinkedHorseshoe.Flex
