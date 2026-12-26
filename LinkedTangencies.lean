import LinkedFamily

/-!
# Persistent tangencies and dense homoclinic tangencies

The curves below are arcs in the forward and backward asymptotic sets
for a *single* smooth diffeomorphism. At every parameter in [-1,1] there
is a tangency between plaques of the invariant Cantor set. At a dense
set of parameters both asymptotic sets are those of the origin itself.
Persistence here refers to this explicit one-parameter family.
-/

noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts

abbrev core := K thirds ×ˢ K fifths

theorem core_invariant (d : ℝ) : family d '' core = core := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨a,ha,b,hb,he⟩ := (strips d).invariant hx hy
    rw [he]
    exact ⟨ha,hb⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨a,ha,b,hb,he⟩ := (reverse (strips d)).invariant hy hx
    exact ⟨(b,a),⟨hb,ha⟩,((family d).symm_apply_eq.mp he).symm⟩

theorem linked {d : ℝ} (hd : d ∈ Icc (-1:ℝ) 1) :
    ∃ x ∈ K thirds, ∃ y ∈ K fifths, x-y = d := by
  have h := HolonomyThickness.difference_eq_interval thirds.presentation.frame
    fifths.presentation.frame 1 2 (by norm_num) (by norm_num) thirds_thick fifths_thick
    (by norm_num) (by change (1:ℝ)-0 ≤ (1+2*1)*(1-0); norm_num)
    (by change (1:ℝ)-0 ≤ (1+2*2)*(1-0); norm_num)
  change {d | ∃ x ∈ K thirds, ∃ y ∈ K fifths, x-y = d} = Icc (0-1:ℝ) (1-0) at h
  simp only [zero_sub,sub_zero] at h
  exact (Set.ext_iff.mp h d).mpr hd

def line (y u : ℝ) : Plane := (1/2-u,y)
def bent (x d u : ℝ) : Plane := (1/2-u,x-d+u^2)

def Unfolds (a : ℝ → Plane) (b : ℝ → ℝ → Plane) (d : ℝ) : Prop :=
  a 0 = b d 0 ∧ a 0 ≠ 0 ∧
  HasDerivAt a ((-1,0) : Plane) 0 ∧ HasDerivAt (b d) ((-1,0) : Plane) 0 ∧
  (∀ u, (a u).1 = (b d u).1) ∧
  HasDerivAt (deriv fun u => (b d u).2 - (a u).2) 2 0 ∧
  HasDerivAt (fun t => (b t 0).2 - (a 0).2) (-1) d

theorem unfolds (x y : ℝ) : Unfolds (line y) (bent x) (x-y) := by
  have h : HasDerivAt (fun u : ℝ => 1/2-u) (-1) 0 :=
    (hasDerivAt_id' _).const_sub _
  have h' : HasDerivAt (fun u : ℝ => x-(x-y)+u^2) 0 0 := by
    simpa using parabola_derivative (x-(x-y)) 0
  refine ⟨by simp [line,bent],by norm_num [line,Prod.mk_eq_zero],
    h.prodMk (hasDerivAt_const _ _),h.prodMk h',fun _ => rfl,?_,?_⟩
  · have he : deriv (fun u => (bent x (x-y) u).2 - (line y u).2) = fun u => 2*u :=
      funext fun u => ((parabola_derivative (x-(x-y)) u).sub_const y).deriv
    rw [he]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)
  · exact ((((hasDerivAt_id' (x-y)).const_sub x).add_const ((0:ℝ)^2)).sub_const y)

theorem entry_range {u : ℝ} (hu : |u| ≤ 1/20) : 1/2+6*u/5 ∈ I := by
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem exit_range {u : ℝ} (hu : |u| ≤ 1/20) : 1/2-u ∈ I := by
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem line_tracks (d : ℝ) {y u : ℝ} (hy : y ∈ K fifths) (hu : |u| ≤ 1/20) :
    follows (family d) (line y u) (0,y) :=
  (strips d).tracks (exit_range hu) hy

theorem bent_tracks (d : ℝ) {x u : ℝ} (hx : x ∈ K thirds) (hu : |u| ≤ 1/20) :
    follows (family d).symm (bent x d u) (family d (x,0)) := by
  unfold bent follows
  rw [← gate d x u (within hx) hu]
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [iterate_succ_apply,Equiv.symm_apply_apply]
  exact (reverse (strips d)).tracks (entry_range hu) hx

/-- Tangency between asymptotic sets of two points in the same invariant set. -/
theorem persistent (d : ℝ) (hd : d ∈ Icc (-1:ℝ) 1) :
    ∃ p ∈ core, ∃ q ∈ core, ∃ a b, Unfolds a b d ∧
      ∀ u : ℝ, |u| ≤ 1/20 → follows (family d) (a u) p ∧
        follows (family d).symm (b d u) q := by
  obtain ⟨x,hx,y,hy,rfl⟩ := linked hd
  have hq : family (x-y) (x,0) ∈ core := by
    have hm : (x,(0:ℝ)) ∈ core := ⟨hx,zero_K fifths⟩
    exact (core_invariant (x-y)) ▸ (mem_image_of_mem (family (x-y)) hm)
  exact ⟨(0,y),⟨zero_K thirds,hy⟩,_,hq,_,_,unfolds x y,fun _ hu =>
    ⟨line_tracks _ hy hu,bent_tracks _ hx hu⟩⟩

/-- The arcs, including the contact point, converge to one fixed saddle. -/
def Homoclinic (d : ℝ) : Prop :=
  family d 0 = 0 ∧ HasFDerivAt (⇑(family d)) (QuadraticBirth.diagonal (1/3) (5/2)) 0 ∧
  ∃ a b, Unfolds a b d ∧ ∀ u : ℝ, |u| ≤ 1/20 →
    Tendsto (fun n : ℕ => (⇑(family d))^[n] (a u)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (⇑(family d).symm)^[n] (b d u)) atTop (𝓝 0)

theorem homoclinic_at {x y : ℝ} (hx : x ∈ ends thirds) (hy : y ∈ ends fifths) :
    Homoclinic (x-y) := by
  refine ⟨(strips _).fixed,derivative _,_,_,unfolds x y,fun u hu => ⟨?_,?_⟩⟩
  · obtain ⟨w,rfl⟩ := hy
    exact (strips _).tail w (exit_range hu)
  · obtain ⟨w,rfl⟩ := hx
    unfold bent
    rw [← gate _ _ u (thirds.toBranches.word_maps w zero_mem) hu]
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [iterate_succ_apply,Equiv.symm_apply_apply]
    exact (reverse (strips _)).tail w (entry_range hu)

theorem dense_homoclinic : Icc (-1:ℝ) 1 ⊆ closure {d | Homoclinic d} := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := linked hd
  refine mem_closure_iff.mpr ?_
  intro V hV hv
  obtain ⟨x',hx',he⟩ := mem_closure_iff.mp (ends_dense hx) _
    (hV.preimage (show Continuous (fun z : ℝ => z-y) by fun_prop)) hv
  obtain ⟨y',hy',hf⟩ := mem_closure_iff.mp (ends_dense hy) _
    (hV.preimage (show Continuous (fun z : ℝ => x'-z) by fun_prop)) hx'
  exact ⟨x'-y',hy',homoclinic_at he hf⟩


end LinkedHorseshoe
