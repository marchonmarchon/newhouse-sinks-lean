import FlexClosing
import FlexLamination
import FlexRank
import LiftedBirth
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

/-! No strip equation is imposed on the parameter space. The only
inputs to the planar open-set theorem are r and the inequality 2 ≤ r. -/
open ManifoldTarget ClassicalNewhouse1996
variable {r : ℕ} {F : CrDiffeo r Plane}

theorem Path.scale_three (R : Path) (n : ℕ)
    (h : ∀ i < n, ‖R.A i - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000) :
    R.scale n ≤ 3^n := by
  induction n with
  | zero => simp [Path.scale]
  | succ n ih =>
    have hu := (both (h n (by omega)) (axis (R.dir n))).2
    rw [norm_axis (R.unit n)] at hu
    change |vert (R.A n) (R.dir n) - 5/2 * 1| ≤ _ at hu
    rw [Path.scale,pow_succ]
    exact mul_le_mul (ih (fun i hi => h i (by omega))) (by linarith [(abs_le.mp hu).2])
      (by linarith [(vert_bound (R.ok n) (R.unit n)).1]) (by positivity)

theorem Good.bounded_pass (G : Good F) (hr : 1 ≤ r) :
    ∃ D : PassData F region, ∀ n, |D.profile.t n| ≤ 3^n := by
  obtain ⟨A,hA⟩ := (G.reverse hr).plaques G.placements.2
  obtain ⟨B,hB⟩ := (G.forward hr).plaques G.placements.1
  obtain ⟨x,hx,y,hy,v,hv,a,ha,hw,hth⟩ := gate_contact G hr A B
  let b : I := ⟨a,by constructor <;> linarith [ha.1,ha.2]⟩
  let c : I := ⟨v,by constructor <;> linarith [hv.1,hv.2]⟩
  let d := deriv (B.Y y) a
  let e := deriv (A.Y x) v
  let s := B.s y
  let t := A.s x
  have hh : ((G.forward hr).path s s b).Bounded d :=
    hB y hy b (show a ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ha.1,ha.2])
  have hh' : ((G.reverse hr).path t t c).Bounded e :=
    hA x hx c (show v ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
  obtain ⟨z,w,h,hin,hout,hsym⟩ := finite_passages G.C s t b c G.small
  obtain ⟨R,S,hR,hS,hJ,hback,hstep⟩ := G.orbit_paths hr h hin hout hsym
  let J := passJac F (fun n => pt (z n 0))
  choose u P _ hu hp hm he using fun n => (R n).rank n (J n) (hJ n) (hstep n)
  have hdir : Tendsto (fun n => (R n).dir n) atTop (𝓝 e) := by
    apply reached hS _ hh'
    intro n i hi
    change ‖(S n).run (axis ((R n).dir n)).swap i‖ ≤ 1
    rw [hback n i hi]
    have hv' := (R n).reverse_bound n (n-i) (by omega)
    simpa only [norm_smul,Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using hv'
  obtain ⟨D,hD⟩ := profile_of_estimates (J := J) R u P (reached hR hu hh) hdir hp hm he
  obtain ⟨P,hP⟩ := G.pass (s := s) (t := t) (a := b) (v := c) (d := d) (e := e)
    ha (by
      rw [show leaf G.C.dual t c = A.Y x v from (A.realize x hx c).symm,
        show leaf G.C s b = B.Y y a from (B.realize y hy b).symm]
      exact hw) (by
      rw [show leaf G.C.dual t c = A.Y x v from (A.realize x hx c).symm,normal_apply]
      exact sub_eq_zero.mpr hth) z w h hin hout D
  refine ⟨P,fun n => ?_⟩
  rw [hP,hD,abs_of_pos ((R n).pos n)]
  exact (R n).scale_three n (hstep n)

theorem Good.passages (G : Good F) (hr : 1 ≤ r) : Nonempty (PassData F region) :=
  ⟨(G.bounded_pass hr).choose⟩

theorem ambient_passes (hr : 2 ≤ r) :
    ∀ᶠ F in 𝓝 (base r), Nonempty (PassData F region) :=
  (eventually_good hr).mono (fun _ ⟨G⟩ => G.passages (by omega))

theorem plane_birth (hr : 1 ≤ r) (D : PassData F region) {W : Set (CrDiffeo r Plane)}
    (hW : W ∈ 𝓝 F) :
    ∀ᶠ n : ℕ in atTop, ∃ f ∈ W, n+1 ∈ sinkPeriods region (⇑f) := by
  obtain ⟨g,hg,hs⟩ := protected_birth hr D.opened D.inside D.entry D.exit D.loc D.miss
    D.profile D.dual D.contact D.tangent
  filter_upwards [hs,hg.eventually hW] with n hn hw
  exact ⟨g n,hw,D.x n,hn.2⟩

/-- A nonempty open set in the entire compact-open Cʳ space of plane
diffeomorphisms. All the sinks counted here stay in one bounded region. -/
theorem plane_newhouse (hr : 2 ≤ r) :
    ∃ U : Set (CrDiffeo r Plane), IsOpen U ∧ base r ∈ U ∧
      Coexistence (fun f : U => (f.val : Plane → Plane)) region := by
  obtain ⟨U,hu,ho,hbase⟩ := mem_nhds_iff.mp (ambient_passes hr)
  have hr' : 1 ≤ r := by omega
  letI : BaireSpace (CrDiffeo r Plane) := CrDiffeo.baireSpace hr'
  letI : BaireSpace U := ho.baireSpace
  refine ⟨U,ho,hbase,coexistence_of_birth
    ((CrDiffeo.stateC1 hr').reparametrize continuous_subtype_val)
    open_region univ dense_univ ?_⟩
  intro f _ W hW hfw N
  obtain ⟨D⟩ := hu f.property
  have ht := (ho.isOpenMap_subtype_val W hW).mem_nhds
    (show f.val ∈ Subtype.val '' W from ⟨f,hfw,rfl⟩)
  obtain ⟨n,⟨_,⟨g,hg,rfl⟩,hs⟩,hn⟩ := ((plane_birth hr' D ht).and (eventually_ge_atTop N)).exists
  exact ⟨g,hg,n+1,hs,by omega⟩


end LinkedHorseshoe.Flex
