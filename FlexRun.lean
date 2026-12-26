import FlexProduct
import FlexSlopes
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

namespace Path
def run (R : Path) (z : Plane) : ℕ → Plane
  | 0 => z
  | n+1 => R.A n (run R z n)

theorem sub_run (R : Path) (z w : Plane) (n : ℕ) :
    R.run (z-w) n = R.run z n - R.run w n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [run,ih,map_sub]; rfl
end Path
end LinkedHorseshoe.Flex
