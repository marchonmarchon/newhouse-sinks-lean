import RussianRescaling2008

/-! Transfer of the 2008 return coordinates (which need not be affine)
back to the original ambient dynamics. The tangent chart is the
invertible derivative of the nonlinear chart at the fixed point. -/
noncomputable section
open Set Filter Topology ClassicalNewhouse1996
namespace RussianNonlinearChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A local nonlinear chart suffices. The exact conjugacy is needed on a
neighborhood, not just at a single point (otherwise derivative transfer
would be invalid). All return derivatives are evaluated at fixed points. -/
theorem transfer_derivative (f : X → X) (n : ℕ) (R φ ψ : X → X)
    (x z : X) (e : X ≃L[ℝ] X) (L : X →L[ℝ] X)
    (hφx : φ x=z) (_hψz : ψ z=x) (hfix : R z=z)
    (hφ : HasFDerivAt φ (e : X →L[ℝ] X) x)
    (hψ : HasFDerivAt ψ (e.symm : X →L[ℝ] X) z)
    (hR : HasFDerivAt R L z)
    (hconj : ∀ᶠ w in 𝓝 x, (f^[n]) w=ψ (R (φ w))) :
    HasFDerivAt (chartReturn f n e x) L 0 := by
  have hRφ : HasFDerivAt (fun w => R (φ w)) (L.comp (e : X →L[ℝ] X)) x := by
    have hh : HasFDerivAt R L (φ x) := by rw [hφx]; exact hR
    exact hh.comp x hφ
  have hψ' : HasFDerivAt ψ (e.symm : X →L[ℝ] X) (R (φ x)) := by
    rw [hφx,hfix]; exact hψ
  have hG := hψ'.comp x hRφ
  have hactual : HasFDerivAt (f^[n])
      ((e.symm : X →L[ℝ] X).comp (L.comp (e : X →L[ℝ] X))) x :=
    hG.congr_of_eventuallyEq hconj
  have hin : HasFDerivAt (fun w : X => x+e.symm w) (e.symm : X →L[ℝ] X) 0 := by
    exact ((e.symm : X →L[ℝ] X).hasFDerivAt).const_add x
  have hx0 : x+e.symm 0=x := by simp
  have hactual' : HasFDerivAt (f^[n])
      ((e.symm : X →L[ℝ] X).comp (L.comp (e : X →L[ℝ] X))) (x+e.symm 0) := by
    rw [hx0]; exact hactual
  have hinner := (hactual'.comp 0 hin).sub_const x
  have hout := (e : X →L[ℝ] X).hasFDerivAt.comp 0 hinner
  have heq : (e : X →L[ℝ] X).comp
      (((e.symm : X →L[ℝ] X).comp (L.comp (e : X →L[ℝ] X))).comp
        (e.symm : X →L[ℝ] X)) = L := by
    ext w
    simp
  rw [heq] at hout
  exact hout

/-- Data for a genuine single-round return in nonlinear coordinates.
`chartJets` is invertibility of the chart differential, not an assumption
about the derivative of the original return. `conjugacy` is the actual
local return relation. -/
structure NonlinearStrip (f : X → X) (U : Set X) (n : ℕ) where
  R : X → X
  φ : X → X
  ψ : X → X
  region : Set X
  sectionSet : Set X
  positive : 0<n
  inverse : ∀ z ∈ region, φ (ψ z)=z
  returns : ∀ z ∈ region, (f^[n]) (ψ z)=ψ (R z)
  chartJets : ∀ z ∈ region, ∃ e : X ≃L[ℝ] X,
    HasFDerivAt φ (e : X →L[ℝ] X) (ψ z) ∧
    HasFDerivAt ψ (e.symm : X →L[ℝ] X) z
  conjugacy : ∀ z ∈ region, ∀ᶠ w in 𝓝 (ψ z), (f^[n]) w=ψ (R (φ w))
  localized : ∀ z ∈ region, R z=z → orbitSet f (ψ z) ⊆ U
  first_return : ∀ z ∈ region, R z=z → ψ z ∈ sectionSet ∧
    ∀ j, 0<j → j<n → (f^[j]) (ψ z) ∉ sectionSet

/-- The derivative-similarity argument and actual itinerary now yield a
localized sink of exactly the prescribed least period. -/
theorem NonlinearStrip.certifies_period {f : X → X} {U : Set X} {n : ℕ}
    (C : NonlinearStrip f U n) (z : X) (hz : z ∈ C.region) (hfix : C.R z=z)
    (L : X →L[ℝ] X) (hL : HasFDerivAt C.R L z) (hsmall : ‖L‖<1) :
    n ∈ sinkPeriods U f := by
  obtain ⟨e,hφ,hψ⟩ := C.chartJets z hz
  have hp : Function.IsPeriodicPt f n (C.ψ z) := by
    change (f^[n]) (C.ψ z)=C.ψ z
    rw [C.returns z hz,hfix]
  obtain ⟨hmark,hfirst⟩ := C.first_return z hz hfix
  have hd := transfer_derivative f n C.R C.φ C.ψ (C.ψ z) z e L
    (C.inverse z hz) rfl hfix hφ hψ hL (C.conjugacy z hz)
  refine ⟨C.ψ z, ?_, least_period_from_first_return f _ n C.positive hp C.sectionSet hmark hfirst⟩
  exact ⟨C.localized z hz hfix,n,e,C.ψ z,0,L,C.positive,by simp,hp,hd,hsmall⟩

end RussianNonlinearChart
