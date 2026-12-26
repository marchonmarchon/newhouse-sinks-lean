import PhysicalLoop
import DiffeoBaire
import LocalAttraction
import Multipliers

/-!
# An open-domain theorem in the Cʳ topology

The domain is the interior of the closure of maps having straightened
saddle loops. Nonemptiness of this interior is a separate geometric
question. The Baire property, the openness and density of the sets with
sinks of large least period, and residual coexistence are conclusions.
-/
noncomputable section
open Set Filter Topology Function ClassicalNewhouse1996
namespace Newhouse.CrDiffeo

variable {r : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]

def loops (r : ℕ) (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (CrDiffeo r X) :=
  {F | Nonempty (ChartLoop E F)}

def domain (r : ℕ) (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (CrDiffeo r X) :=
  interior (closure (loops r X E))

/-- Every neighborhood of a map in the closure contains maps with sinks
of every sufficiently large exact least period. Each period may require
a different perturbation. -/
theorem birth_in_closure (hr : 1 ≤ r) {F : CrDiffeo r X}
    (hF : F ∈ closure (loops r X E)) {V : Set (CrDiffeo r X)} (hV : IsOpen V) (ht : F ∈ V) :
    ∀ᶠ n : ℕ in atTop, ∃ G ∈ V, n ∈ sinkPeriods univ G := by
  obtain ⟨H,hH,⟨A⟩⟩ := mem_closure_iff.mp hF V hV ht
  obtain ⟨G,x,hG,_,hs⟩ := A.closing_sequence hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hG.eventually (hV.mem_nhds hH)).and hs)
  filter_upwards [eventually_ge_atTop (N+A.k)] with n hn
  obtain ⟨hv,hx,hp⟩ := hN (n-A.k) (by omega)
  exact ⟨G (n-A.k),hv,x (n-A.k),hx,hp.trans (by omega)⟩

/-- Baire conclusion in any open subset of the closure of the chart loops.
No genericity or persistence of sinks is a hypothesis. -/
theorem open_of_closure (hr : 1 ≤ r) {U : Set (CrDiffeo r X)}
    (ho : IsOpen U) (hd : U ⊆ closure (loops r X E)) :
    Coexistence (fun F : U => (F.val : X → X)) univ := by
  letI : BaireSpace (CrDiffeo r X) := baireSpace hr
  letI : BaireSpace U := ho.baireSpace
  refine coexistence_of_birth ((stateC1 hr).reparametrize continuous_subtype_val)
    isOpen_univ univ dense_univ ?_
  intro F _ W hW hF N
  have ht : F.val ∈ Subtype.val '' W := ⟨F,hF,rfl⟩
  have hb := birth_in_closure hr (hd F.property) (ho.isOpenMap_subtype_val W hW) ht
  obtain ⟨n,⟨_,⟨G,hg,rfl⟩,hs⟩,hn⟩ := (hb.and (eventually_gt_atTop N)).exists
  exact ⟨G,hg,n,hs,hn⟩

/-- This identifies the precise nonemptiness question for the open set. -/
theorem open_domain (hr : 1 ≤ r) (hne : (domain r X E).Nonempty) :
    ∃ U : Set (CrDiffeo r X), IsOpen U ∧ U.Nonempty ∧
      Coexistence (fun F : U => (F.val : X → X)) univ := by
  exact ⟨domain r X E,isOpen_interior,hne,
    open_of_closure (E := E) hr isOpen_interior interior_subset⟩

end Newhouse.CrDiffeo
