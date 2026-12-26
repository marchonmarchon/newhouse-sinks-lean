import FlexRun
import FlexCompare
import FlexWord
import FlexSecants

/-!
# Derivative paths of finite passages

The forward and reversed paths of operators converge at each fixed index
to the fields along the two prescribed infinite trajectories. The finite
products are derivatives of actual iterates. Their reverse products undo
the motion of the expanding vector, with its terminal scale normalized.
-/

noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

variable {C : System}

private def pairAt (z : ℕ → Pt) (i : ℕ) : Pt := ((z i).1,(z (i+1)).2)

private def along (D : Field C) (w : Code) (z : ℕ → Pt) : Path where
  A i := D.M (w i) (pairAt z i) (pairAt z i)
  ok _ := D.near _ _ _

private theorem along_limit (D : Field C) {s : Code} {a : I}
    {z : ℕ → ℕ → Pt} {w : ℕ → Code}
    (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (C.forwardCode s a i)))
    (hw : ∀ i, ∀ᶠ n in atTop, w n i = s i) (i : ℕ) :
    Tendsto (fun n => (along D (w n) (z n)).A i) atTop (𝓝 ((D.path s s a).A i)) := by
  have hp : Tendsto (fun n => pairAt (z n) i) atTop (𝓝 (mixed C s a i)) :=
    (hz i).fst_nhds.prodMk_nhds (hz (i+1)).snd_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw i,Metric.tendsto_nhds.mp hp ε hε] with n hn h
  simp only [along, Field.path, hn, dist_eq_norm]
  apply lt_of_le_of_lt (D.lip _ _ _ _ _)
  rw [max_self]
  exact (mul_le_of_le_one_left dist_nonneg (by norm_num : (1:ℝ)/5000 ≤ 1)).trans_lt h

namespace Good
variable {r : ℕ} {F : CrDiffeo r Plane} (G : Good F) (hr : 1 ≤ r)

private theorem along_deriv {z : ℕ → Pt} {w : Code} {n : ℕ}
    (h : ∀ i < n, (z (i+1)).1 = G.C.stable (w i) ((z i).1, (z (i+1)).2) ∧
        (z i).2 = G.C.unstable (w i) ((z i).1, (z (i+1)).2))
    (i : ℕ) (hi : i ≤ n) (u : Plane) :
    fderiv ℝ ((⇑F)^[i]) (pt (z 0)) u = (along (G.forward hr) w z).run u i := by
  have hd := F.regular.differentiable (by simpa using (by omega : r ≠ 0))
  induction i with
  | zero => simp [Path.run]
  | succ i ih =>
    have hs : pt (z i) = src G.C (w i) (pairAt z i) :=
      Prod.ext rfl (congrArg Subtype.val (h i hi).2)
    rw [iterate_succ',fderiv_comp _ (hd _) (hd.iterate i _),
      G.realizes_segment h i (by omega),ContinuousLinearMap.comp_apply,ih (by omega),
      Path.run,hs,← G.forward_self hr (w i) (pairAt z i)]
    rfl

private theorem along_back (z : ℕ → Pt) (w : Code) (n i : ℕ) (hi : i ≤ n) :
    let R := along (G.forward hr) w z
    let S := along (G.reverse hr) (fun i => w (n-1-i)) (fun i => (z (n-i)).swap)
    S.run (axis (R.dir n)).swap i = (R.scale n)⁻¹ • (R.vec (n-i)).swap := by
  intro R S
  induction i with
  | zero =>
    rw [Path.run,Nat.sub_zero,Path.vec]
    change _ = (R.scale n)⁻¹ • (R.scale n • (axis (R.dir n)).swap)
    rw [inv_smul_smul₀ (R.pos n).ne']
  | succ i ih =>
    let j := n-1-i
    have hj : n-i = j+1 := by unfold j; omega
    have hj' : n-(i+1) = j := by unfold j; omega
    have undo (u : Plane) : S.A i ((R.A j u).swap) = u.swap := by
      have he : pairAt (fun k => (z (n-k)).swap) i = (pairAt z j).swap := by
        simp only [pairAt,hj,hj']; rfl
      simp only [S,R,along,he]
      exact G.reverse_forward hr (w j) (pairAt z j) (pairAt z j) u
    rw [Path.run,ih (by omega),map_smul,hj,hj',← R.next j,undo]

/-- The derivative data of an arbitrary family of passages whose two ends
converge with their prescribed symbols. -/
theorem orbit_paths {s t : Code} {a v : I} {z : ℕ → ℕ → Pt} {w : ℕ → Code}
    (h : ∀ n i, i < n →
      (z n (i+1)).1 = G.C.stable (w n i) ((z n i).1, (z n (i+1)).2) ∧
      (z n i).2 = G.C.unstable (w n i) ((z n i).1, (z n (i+1)).2))
    (hin : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (G.C.forwardCode s a i)))
    (hout : ∀ i, Tendsto (fun n => (z n (n-i)).swap) atTop (𝓝 (G.C.dual.forwardCode t v i)))
    (hsym : ∀ i, ∀ᶠ n in atTop, w n i = s i ∧ w n (n-1-i) = t i) :
    ∃ R S : ℕ → Path,
      (∀ i, Tendsto (fun n => (R n).A i) atTop (𝓝 (((G.forward hr).path s s a).A i))) ∧
      (∀ i, Tendsto (fun n => (S n).A i) atTop (𝓝 (((G.reverse hr).path t t v).A i))) ∧
      (∀ n (u : Plane), fderiv ℝ ((⇑F)^[n]) (pt (z n 0)) u = (R n).run u n) ∧
      (∀ n i, i ≤ n → (S n).run (axis ((R n).dir n)).swap i =
        ((R n).scale n)⁻¹ • ((R n).vec (n-i)).swap) ∧
      ∀ n i, i < n → ‖(R n).A i - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000 := by
  refine ⟨fun n => along (G.forward hr) (w n) (z n),
    fun n => along (G.reverse hr) (fun i => w n (n-1-i)) (fun i => (z n (n-i)).swap),
    along_limit _ hin (fun i => (hsym i).mono fun _ h => h.1),
    along_limit _ hout (fun i => (hsym i).mono fun _ h => h.2),
    fun n => G.along_deriv hr (h n) n le_rfl,
    fun n => G.along_back hr (z n) (w n) n,
    fun n i _ => G.secant_bound hr (w n i) (pairAt (z n) i) (pairAt (z n) i)⟩

end Good
end LinkedHorseshoe.Flex
