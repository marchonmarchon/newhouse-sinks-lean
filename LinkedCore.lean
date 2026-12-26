import LinkedCoexistence

/-!
# Uniform hyperbolicity and mixing of the invariant Cantor product

On the compact invariant set the n-step derivative is exactly diagonal
with factors (1/3)^n and (5/2)^n. We prove mixing and density of periodic
points by concatenating words in the two time directions. The argument
covers boundary addresses, including the origin.
-/
noncomputable section
namespace LinkedHorseshoe
open Set Function Filter Topology BoundedDistortion QuadraticBirth DynamicalCantor DynamicalContacts

theorem core_compact : IsCompact core :=
  thirds.presentation.limit_compact.prod fifths.presentation.limit_compact

/-- Extension from strip interiors by continuity of the state derivative. -/
theorem on_core (d : ℝ) {p : Plane} (hp : p ∈ core) :
    HasFDerivAt (⇑(family d)) (linear 1) p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy⟩ := hp
  obtain ⟨b,z,hz,rfl⟩ := uncons hy
  let B := fun p : Plane => (p.1,fifths.toBranches.f b p.2)
  have hB : Continuous B := by
    change Continuous (fun p : Plane => (p.1,(if b then 3/5 else 0)+2/5*p.2))
    fun_prop
  let D := fun p : Plane => fderiv ℝ (⇑(family d)) (B p)
  have hc : Continuous D := state.deriv.comp (continuous_const.prodMk hB)
  have hsub : closure square ⊆ {p | D p = linear 1} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    intro p hp
    exact (strip_derivative d b hp.1 hp.2).fderiv
  have hxz : (x,z) ∈ closure square := by
    rw [closure_prod_eq,closure_Ioo zero_ne_one]
    exact ⟨within hx,within hz⟩
  have he : D (x,z) = linear 1 := hsub hxz
  rw [← he]
  exact (state.diff d _).hasFDerivAt

theorem hyperbolic (d : ℝ) {p : Plane} (hp : p ∈ core) (n : ℕ) :
    HasFDerivAt ((⇑(family d))^[n]) (linear n) p := by
  induction n generalizing p with
  | zero =>
    have hl : linear 0 = ContinuousLinearMap.id ℝ Plane := by
      ext <;> simp [linear,QuadraticBirth.diagonal]
    rw [hl]
    exact hasFDerivAt_id _
  | succ n ih =>
    have hf : family d p ∈ core := (core_invariant d) ▸ mem_image_of_mem (family d) hp
    have he : (linear n).comp (linear 1) = linear (n+1) := by
      ext <;> simp [linear,QuadraticBirth.diagonal,pow_succ]
    rw [iterate_succ,← he]
    exact (ih hf).comp p (on_core d hp)

theorem crosses (d : ℝ) (w : List Bool) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (⇑(family d))^[w.length] (x,fifths.toBranches.word w y) =
      (thirds.toBranches.word w.reverse x,y) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,Branches.word,iterate_succ_apply,
      (strips d).strip b _ _ hx (fifths.toBranches.word_maps w hy),List.reverse_cons,
      Branches.word_append]
    exact ih (thirds.toBranches.maps b hx)

private theorem prefix_in {S : System} {x : ℝ} (hx : x ∈ K S) {V : Set ℝ} (hV : V ∈ 𝓝 x) :
    ∃ w : List Bool, ∀ v z, z ∈ I → S.toBranches.word (w ++ v) z ∈ V := by
  obtain ⟨n,p,hp,hsub⟩ := S.presentation.small_box S.vanishing_mesh hx hV
  obtain ⟨w,_,rfl⟩ := (S.mem_level n p).mp hp
  exact ⟨w,fun v z hz => hsub (S.cyl_nested w v (S.word_in_cylinder _ hz))⟩

private theorem two_sides {x y : ℝ} (hx : x ∈ K thirds) (hy : y ∈ K fifths)
    {U V : Set ℝ} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y) :
    ∀ᶠ n : ℕ in atTop, ∃ w : List Bool, w.length = n ∧
      (∀ z ∈ I, thirds.toBranches.word w.reverse z ∈ U) ∧
      (∀ z ∈ I, fifths.toBranches.word w z ∈ V) := by
  obtain ⟨a,ha⟩ := prefix_in hx hU
  obtain ⟨b,hb⟩ := prefix_in hy hV
  filter_upwards [eventually_ge_atTop (a.length+b.length)] with n hn
  let c := List.replicate (n-(a.length+b.length)) false
  refine ⟨b ++ (c ++ a.reverse),?_,?_,hb _⟩
  · simp only [List.length_append,List.length_reverse,c,List.length_replicate]
    omega
  · rw [List.reverse_append,List.reverse_append,List.reverse_reverse,List.append_assoc]
    exact ha _

/-- All sufficiently large times connect any two relative neighborhoods. -/
theorem mixing (d : ℝ) {p q : Plane} (hp : p ∈ core) (hq : q ∈ core)
    {U V : Set Plane} (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 q) :
    ∀ᶠ n : ℕ in atTop, ∃ r ∈ core, r ∈ U ∧ (⇑(family d))^[n] r ∈ V := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,b⟩ := q
  obtain ⟨U₁,h₁,U₂,h₂,hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V₁,h₃,V₂,h₄,hsub'⟩ := mem_nhds_prod_iff.mp hV
  filter_upwards [two_sides hq.1 hp.2 h₃ h₂] with n hn
  obtain ⟨w,rfl,hw,hw'⟩ := hn
  refine ⟨(x,fifths.toBranches.word w b),⟨hp.1,word_mem hq.2 w⟩,
    hsub ⟨mem_of_mem_nhds h₁,hw' b (within hq.2)⟩,?_⟩
  rw [crosses d w (within hp.1) (within hq.2)]
  exact hsub' ⟨hw x (within hp.1),mem_of_mem_nhds h₄⟩

/-- Every relative neighborhood contains periodic points. Here n is
a return time and need not be the least period. -/
theorem periodic (d : ℝ) {p : Plane} (hp : p ∈ core) {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∀ᶠ n : ℕ in atTop, ∃ r ∈ core, r ∈ U ∧ IsPeriodicPt (family d) n r := by
  obtain ⟨x,y⟩ := p
  obtain ⟨U₁,h₁,U₂,h₂,hsub⟩ := mem_nhds_prod_iff.mp hU
  filter_upwards [two_sides hp.1 hp.2 h₁ h₂,eventually_gt_atTop 0] with n hn hpos
  obtain ⟨w,rfl,hw,hw'⟩ := hn
  obtain ⟨a,ha,ha',he⟩ := thirds.close_word w.reverse (by simpa)
  obtain ⟨b,hb,hb',hf⟩ := fifths.close_word w hpos
  refine ⟨(a,b),⟨ha,hb⟩,hsub ⟨he ▸ hw a ha',hf ▸ hw' b hb'⟩,?_⟩
  have h := crosses d w ha' hb'
  rw [he,hf] at h
  exact h


end LinkedHorseshoe
