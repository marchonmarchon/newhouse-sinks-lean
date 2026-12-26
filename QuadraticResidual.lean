import QuadraticBirth

/-!
# From dense exact quadratic unfoldings to infinitely many sinks

The period and origin of the local model may change with the base parameter.
A full orbit must stay in U, including the intermediate stages of the
coordinate return. The transversality assumption is an open
reparametrization. This result is conditional on density of these exact
models. It is not a deduction of that density from an initial tangency.
-/

noncomputable section
open Function Filter Topology Set ClassicalNewhouse1996
namespace QuadraticBirth

/-- Transfer a least-period label back through a conjugacy to an iterate.
Its actual value for f may exceed m. The lower bound m is sufficient and
does not require a no-early-return hypothesis between chart visits. -/
theorem transfer_period (f : Plane → Plane) (n : ℕ) (hn : 0 < n)
    (e : Plane ≃L[ℝ] Plane) (o : Plane) (U : Set Plane)
    (hU : ∀ x ∈ box, ∀ i < n, f^[i] (o + e.symm x) ∈ U)
    {m : ℕ} (h : m ∈ sinkPeriods box (chartReturn f n e o)) :
    ∃ d ∈ sinkPeriods U f, m ≤ d := by
  let g := chartReturn f n e o
  let ψ := fun x : Plane => o + e.symm x
  let φ := fun x : Plane => e (x-o)
  have hψ : Semiconj ψ g (f^[n]) := by
    intro x
    simp [ψ,g,chartReturn]
  have hφ : Semiconj φ (f^[n]) g := by
    intro x
    simp [φ,g,chartReturn]
  obtain ⟨x,⟨hloc,r,b,a,z,L,hr,hx,hper,hd,hL⟩,hm⟩ := h
  have hp : IsPeriodicPt f (n*r) (ψ x) := by
    change f^[n*r] (ψ x) = ψ x
    rw [iterate_mul,← hψ.iterate_right r x]
    exact congrArg ψ hper.eq
  have hloc' : orbitSet f (ψ x) ⊆ U := by
    rintro _ ⟨j,rfl⟩
    change f^[j] (ψ x) ∈ U
    rw [← Nat.mod_add_div j n, iterate_add_apply, iterate_mul, ← hψ.iterate_right (j/n) x]
    exact hU _ (hloc ⟨j/n,rfl⟩) _ (Nat.mod_lt _ hn)
  have hcoord (w : Plane) : ψ a + (e.trans b).symm w = ψ (a + b.symm w) := by
    change o + e.symm a + e.symm (b.symm w) = o + e.symm (a + b.symm w)
    rw [map_add,add_assoc]
  have heq : chartReturn f (n*r) (e.trans b) (ψ a) = chartReturn g r b a := by
    funext w
    rw [chartReturn,hcoord,iterate_mul,← hψ.iterate_right r (a + b.symm w)]
    let v := g^[r] (a + b.symm w)
    change b (e ((o + e.symm v) - (o + e.symm a))) = b (v-a)
    rw [add_sub_add_left_eq_sub, map_sub, e.apply_symm_apply, e.apply_symm_apply]
  have hs : LocalSink U f (ψ x) :=
    ⟨hloc',n*r,e.trans b,ψ a,z,L,Nat.mul_pos hn hr,by rw [hx,hcoord],hp,
      by rw [heq]; exact hd,hL⟩
  refine ⟨minimalPeriod f (ψ x),⟨ψ x,hs,rfl⟩,?_⟩
  have hperiod := (isPeriodicPt_minimalPeriod f (ψ x)).iterate n
  have hback : IsPeriodicPt g (minimalPeriod f (ψ x)) x := by
    have hi : φ (ψ x) = x := by simp [φ,ψ]
    simpa only [hi] using hperiod.map hφ
  rw [← hm]
  exact hback.minimalPeriod_le (hp.minimalPeriod_pos (Nat.mul_pos hn hr))

variable {P : Type*} [TopologicalSpace P]

/-- Required geometry at one parameter. The neighborhood in μ, the chart,
the number of iterates n, and both multipliers may depend on t.
There is no assumption about the existence of sinks. -/
def ExactModelAt (F : P → Plane → Plane) (U : Set Plane) (t : P) : Prop :=
  ∃ (p : ℝ → P) (n : ℕ) (e : Plane ≃L[ℝ] Plane) (o : Plane) (l g c : ℝ),
    p 0 = t ∧ ContinuousAt p 0 ∧ IsOpenMap p ∧ 0 < n ∧ 2 ≤ |g| ∧ |l*g| < 1 ∧
    (∀ᶠ μ in 𝓝 (0:ℝ), Model (chartReturn (F (p μ)) n e o) l g c μ) ∧
    ∀ᶠ μ in 𝓝 (0:ℝ), ∀ x ∈ box, ∀ i < n, (F (p μ))^[i] (o + e.symm x) ∈ U

/-- A dense Gδ subset has infinitely many distinct localized sink orbits,
assuming dense exact model parameters. The individual windows come from
the two strip formulas and the multiplier bounds. -/
theorem residual_of_dense_models [BaireSpace P]
    (F : P → Plane → Plane) (U : Set Plane)
    (hd : Dense {t | ExactModelAt F U t}) :
    ∃ D : ℕ → Set P, (∀ N, IsOpen (D N)) ∧ (∀ N, Dense (D N)) ∧
      Dense (⋂ N, D N) ∧ (⋂ N, D N) ⊆ {t | (sinkOrbits U (F t)).Infinite} := by
  let D := fun N : ℕ => interior {t | ∃ m ∈ sinkPeriods U (F t), N < m}
  have hopen (N : ℕ) : IsOpen (D N) := isOpen_interior
  have hdense (N : ℕ) : Dense (D N) := by
    apply dense_iff_inter_open.mpr
    intro V hV hne
    obtain ⟨t,htV,p,n,e,o,l,g,c,hp,hc,ho,hn,hg,hlg,hmodel,hU⟩ :=
      hd.inter_open_nonempty V hV hne
    let W := {μ | ∀ x ∈ box, ∀ i < n, (F (p μ))^[i] (o + e.symm x) ∈ U} ∩ p ⁻¹' V
    have hW : W ∈ 𝓝 (0:ℝ) := inter_mem hU (hc (hV.mem_nhds (by rw [hp]; exact htV)))
    have hbirth := birth_windows (fun μ => chartReturn (F (p μ)) n e o) l g c hg hlg hmodel W hW
    obtain ⟨k,⟨a,b,hab,hsub,hband⟩,hk⟩ := (hbirth.and (eventually_ge_atTop N)).exists
    obtain ⟨μ,hμ⟩ := nonempty_Ioo.mpr hab
    have hinc : p '' (Ioo a b) ⊆ {t | ∃ m ∈ sinkPeriods U (F t), N < m} := by
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨d,hd',hd''⟩ := transfer_period (F (p v)) n hn e o U (hsub hv).1 (hband v hv)
      exact ⟨d,hd',lt_of_lt_of_le (Nat.lt_succ_of_le hk) hd''⟩
    exact ⟨p μ,(hsub hμ).2,(interior_maximal hinc (ho _ isOpen_Ioo)) ⟨μ,hμ,rfl⟩⟩
  refine ⟨D,hopen,hdense,dense_iInter_of_isOpen_nat hopen hdense,?_⟩
  intro t ht
  exact infinite_orbits_of_unbounded_periods U (F t)
    (fun N => show t ∈ {u | ∃ m ∈ sinkPeriods U (F u), N < m} from
      interior_subset (mem_iInter.mp ht N))

end QuadraticBirth

