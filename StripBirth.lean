import StripBase
import StripWords
import ProtectedBirth

/-!
# Sink formation under arbitrary changes of the fold

The finite itineraries are selected independently of the gate's shape.
The perturbation closes the orbit in the gap between the images of the
two strips. Thus every perturbed map still satisfies the strip equations.
-/
noncomputable section
namespace LinkedHorseshoe
open Newhouse QuadraticBirth Set Function Filter Topology BoundedDistortion
  DynamicalCantor DynamicalContacts ClassicalNewhouse1996
variable {r : ℕ}

def Contact (F : CrDiffeo r Plane) : Prop :=
  ∃ x ∈ K thirds, ∃ y ∈ K fifths, ∃ v ∈ J, ∃ a ∈ Ioo (1/3:ℝ) (2/3),
    F (x,v) = (a,y) ∧ (fderiv ℝ (⇑F) (x,v) (0,1)).2 = 0

def zone : Set Plane := Prod.fst ⁻¹' Ioo (1/3:ℝ) (2/3)

theorem strips_unchanged {F G : CrDiffeo r Plane} (hf : F ∈ fixedStrips r)
    (h : ∀ z, F z ∉ zone → G z = F z) : G ∈ fixedStrips r := by
  intro b x y hx hy
  have he := hf b x y hx hy
  refine (h _ ?_).trans he
  rw [he]
  change (if b then 2/3 else 0)+1/3*x ∉ Ioo (1/3:ℝ) (2/3)
  intro hv
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;>
    linarith [hx.1,hx.2,hv.1,hv.2]

theorem strip_birth (hr : 1 ≤ r) (F : fixedStrips r) (hc : Contact F.val)
    {V : Set (fixedStrips r)} (hV : IsOpen V) (hFV : F ∈ V) :
    ∀ᶠ n : ℕ in atTop, ∃ G ∈ V, n+1 ∈ sinkPeriods square (⇑G.val) := by
  obtain ⟨x,hx,y,hy,v,hv,a,ha,hp,ht⟩ := hc
  have ha' : a ∈ J := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨w,hw,hx',hy'⟩ := create_words hx hy ha' hv
  let z := fun n => (a,fifths.toBranches.word (w n) v)
  let e := fun n => (thirds.toBranches.word (w n).reverse a,v)
  have it (n : ℕ) : (⇑F.val)^[n] (z n) = e n ∧
      HasFDerivAt ((⇑F.val)^[n]) (linear n) (z n) ∧
      ∀ j < n, (⇑F.val)^[j] (z n) ∈ square ∧ (⇑F.val)^[j+1] (z n) ∉ zone := by
    have h := strip_itinerary F.property (w n) ha' hv
    rw [hw] at h
    exact h
  have hen : Tendsto z atTop (𝓝 (a,y)) := tendsto_const_nhds.prodMk_nhds hy'
  have hexit : Tendsto (fun n => (⇑F.val)^[n] (z n)) atTop (𝓝 (x,v)) :=
    (hx'.prodMk_nhds tendsto_const_nhds).congr' (Eventually.of_forall fun n => (it n).1.symm)
  have loc : ∀ n j, j ≤ n → (⇑F.val)^[j] (z n) ∈ square := by
    intro n j hj
    rcases hj.eq_or_lt with rfl | hj'
    · rw [(it _).1]
      exact ⟨word_maps thirds _ ha',hv⟩
    exact ((it n).2.2 _ hj').1
  have miss : ∀ n j, 0 < j → j ≤ n → (⇑F.val)^[j] (z n) ∉ zone := by
    rintro n (_ | j) hj hj'
    · omega
    exact ((it n).2.2 j (by omega)).2
  have he : passJac F.val z = linear := funext fun n => (it n).2.1.fderiv
  have hprof : RankProfile (passJac F.val z) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) :=
    he.symm ▸ strip_profile
  have hopen : IsOpen zone := isOpen_Ioo.preimage continuous_fst
  obtain ⟨G,hG,hs⟩ := protected_birth hr hopen (show (a,y) ∈ zone from ha) hen hexit loc
    miss hprof ⟨(0,1),ContinuousLinearMap.snd ℝ ℝ ℝ,rfl,rfl⟩ hp ht
  obtain ⟨V',hV',rfl⟩ := isOpen_induced_iff.mp hV
  filter_upwards [hs,hG.eventually (hV'.mem_nhds (show F.val ∈ V' from hFV))]
    with n hn hmem
  exact ⟨⟨G n,strips_unchanged F.property hn.1⟩,hmem,z n,hn.2⟩

end LinkedHorseshoe
