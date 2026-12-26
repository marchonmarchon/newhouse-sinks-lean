import ClassicalNewhouse1996
import NonlinearReturn1996

/-! Integration of the nonlinear error estimates with the existing
quantitative sink theorem. Exact local linear dynamics are assumed;
this is not a proof of the dense-tangency theorem. -/

noncomputable section
open ClassicalNewhouse1996 NonlinearReturn1996
namespace NonlinearBridge1996

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Rescaling of the true smooth transition composed with n linear local
iterates. Unstable input to K,H is measured relative to the outgoing
homoclinic point; A is the stable part of the n-th iterate and t is the
inverse unstable multiplier to the n-th power. -/
def rescaledReturn (A : E →L[ℝ] E) (Q : E) (t ρ : ℝ)
    (K : E → ℝ → E) (H : E → ℝ → ℝ) (z : E × ℝ) : E × ℝ :=
  (t⁻¹ • (K (sx A Q t z) (uy t z)-Q),
    (t^2)⁻¹ * (H (sx A Q t z) (uy t z)-t*ρ))

omit [CompleteSpace E] in
/-- The parameter center cancels the stable-input correction exactly.
Dropping that correction would generally leave an unbounded error. -/
theorem rescaled_return_error_identity
    (A : E →L[ℝ] E) (Q v : E) (t ρ a M : ℝ)
    (Ck : E → ℝ → E) (Rk : ℝ → E)
    (Ch : E → ℝ → ℝ) (Rh : ℝ → ℝ)
    (K : E → ℝ → E) (H : E → ℝ → ℝ)
    (ht : t ≠ 0) (hc : a+Ch (A Q) 0=t*ρ+t^2*M)
    (hK : ∀ x u, K x u=Q+u • v+Ck x u+Rk u)
    (hH : ∀ x u, H x u=a-u^2+Ch x u+Rh u)
    (z : E × ℝ) :
    rescaledReturn A Q t ρ K H z-parabola v M z =
      (scaledError A Q t t Ck Rk 0 z,
       scaledError A Q t (t^2) Ch Rh (Ch (A Q) 0) z) := by
  apply Prod.ext
  · change t⁻¹ • (K (sx A Q t z) (uy t z)-Q)-z.2 • v =
      t⁻¹ • (Ck (sx A Q t z) (uy t z)+Rk (uy t z)-0)
    rw [hK]
    have hs : Q+uy t z • v+Ck (sx A Q t z) (uy t z)+Rk (uy t z)-Q =
        uy t z • v+(Ck (sx A Q t z) (uy t z)+Rk (uy t z)) := by abel
    rw [hs, smul_add, smul_smul, sub_zero]
    have hu : t⁻¹ * uy t z = z.2 := by unfold uy; field_simp [ht]
    rw [hu]
    abel
  · change (t^2)⁻¹ * (H (sx A Q t z) (uy t z)-t*ρ)-(M-z.2^2) =
      (t^2)⁻¹ * (Ch (sx A Q t z) (uy t z)+Rh (uy t z)-Ch (A Q) 0)
    rw [hH]
    have ha : a=t*ρ+t^2*M-Ch (A Q) 0 := by linarith [hc]
    rw [ha]
    unfold uy
    field_simp [ht]; ring

omit [CompleteSpace E] in
/-- A genuinely nonlinear transition gives a strictly contracting fixed
point, once unscaled mean-value bounds and a center are available.
No value or Lipschitz estimate on the final rescaled map is assumed. -/
theorem nonlinear_return_errors
    (A : E →L[ℝ] E) (Q v : E) (t ρ a M B : ℝ)
    (Ck : E → ℝ → E) (Rk : ℝ → E)
    (Ch : E → ℝ → ℝ) (Rh : ℝ → ℝ)
    (K : E → ℝ → E) (H : E → ℝ → ℝ)
    (ht0 : t ≠ 0) (ht : |t| ≤ 1) (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B)
    (_hv : ‖v‖ ≤ 1/4) (_hM : |M| ≤ 1/64) (hA : 128*B^2*‖A‖ ≤ |t|)
    (hsmall : 128*B*|t| ≤ 1)
    (hc : a+Ch (A Q) 0=t*ρ+t^2*M)
    (hK : ∀ x u, K x u=Q+u • v+Ck x u+Rk u)
    (hH : ∀ x u, H x u=a-u^2+Ch x u+Rh u)
    (hck : CouplingBounds Ck B (2*B*‖A‖) |t|)
    (hch : CouplingBounds Ch B (2*B*‖A‖) |t|)
    (hck0 : Ck 0 0=0) (hrk0 : Rk 0=0) (hrh0 : Rh 0=0)
    (hrk : ∀ u u', |u| ≤ |t| * r → |u'| ≤ |t| * r →
      ‖Rk u-Rk u'‖ ≤ B*|t| * |u-u'|)
    (hrh : ∀ u u', |u| ≤ |t| * r → |u'| ≤ |t| * r →
      ‖Rh u-Rh u'‖ ≤ B*|t^2| * |u-u'|)
    :
    (∀ z, ‖z‖ ≤ radius → ‖rescaledReturn A Q t ρ K H z-parabola v M z‖ ≤ 1/32) ∧
    (∀ z w, ‖z‖ ≤ radius → ‖w‖ ≤ radius →
      ‖(rescaledReturn A Q t ρ K H z-parabola v M z)-
        (rescaledReturn A Q t ρ K H w-parabola v M w)‖ ≤ (1/4:ℝ)*‖z-w‖) := by
  let eK := scaledError A Q t t Ck Rk (0:E)
  let eH := scaledError A Q t (t^2) Ch Rh (Ch (A Q) 0)
  have hden : |t|^2 ≤ |t| := by
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht)]
  have hden2 : |t|^2 ≤ |t^2| := by rw [abs_pow]
  have ht2 : t^2 ≠ 0 := pow_ne_zero _ ht0
  have hkLip : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      ‖eK z-eK w‖ ≤ (1/32:ℝ)*‖z-w‖ :=
    scaled_error_lipschitz A Q t t B Ck Rk 0 hB hQ ht ht0 hden hA hsmall hck hrk
  have hhLip : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      ‖eH z-eH w‖ ≤ (1/32:ℝ)*‖z-w‖ :=
    scaled_error_lipschitz A Q t (t^2) B Ch Rh (Ch (A Q) 0)
      hB hQ ht ht2 hden2 hA hsmall hch hrh
  have hk0 : ‖eK 0‖ ≤ (1/128:ℝ) :=
    stable_center_bound A Q t B Ck Rk hB hQ ht0 ht hA hck hck0 hrk0
  have hh0 : ‖eH 0‖ ≤ (1/128:ℝ) := by
    simp [eH, scaledError, sx, uy, hrh0]
  have heq : ∀ z, rescaledReturn A Q t ρ K H z-parabola v M z=(eK z,eH z) :=
    rescaled_return_error_identity A Q v t ρ a M Ck Rk Ch Rh K H ht0 hc hK hH
  constructor
  · intro z hz
    rw [heq, Prod.norm_def]
    apply max_le
    · exact (error_value_from_center eK hk0 hkLip z hz).trans (by norm_num)
    · exact (error_value_from_center eH hh0 hhLip z hz).trans (by norm_num)
  · intro z w hz hw
    rw [heq z, heq w, Prod.norm_def]
    apply max_le
    · exact (hkLip z w hz hw).trans (by gcongr; norm_num)
    · exact (hhLip z w hz hw).trans (by gcongr; norm_num)

/-- Local sink, using the derived nonlinear bounds. -/
theorem nonlinear_return_sink
    (A : E →L[ℝ] E) (Q v : E) (t ρ a M B : ℝ)
    (Ck : E → ℝ → E) (Rk : ℝ → E)
    (Ch : E → ℝ → ℝ) (Rh : ℝ → ℝ)
    (K : E → ℝ → E) (H : E → ℝ → ℝ)
    (ht0 : t ≠ 0) (ht : |t| ≤ 1) (hB : 1 ≤ B) (hQ : ‖Q‖ ≤ B)
    (hv : ‖v‖ ≤ 1/4) (hM : |M| ≤ 1/64) (hA : 128*B^2*‖A‖ ≤ |t|)
    (hsmall : 128*B*|t| ≤ 1)
    (hc : a+Ch (A Q) 0=t*ρ+t^2*M)
    (hK : ∀ x u, K x u=Q+u • v+Ck x u+Rk u)
    (hH : ∀ x u, H x u=a-u^2+Ch x u+Rh u)
    (hck : CouplingBounds Ck B (2*B*‖A‖) |t|)
    (hch : CouplingBounds Ch B (2*B*‖A‖) |t|)
    (hck0 : Ck 0 0=0) (hrk0 : Rk 0=0) (hrh0 : Rh 0=0)
    (hrk : ∀ u u', |u| ≤ |t| * r → |u'| ≤ |t| * r →
      ‖Rk u-Rk u'‖ ≤ B*|t| * |u-u'|)
    (hrh : ∀ u u', |u| ≤ |t| * r → |u'| ≤ |t| * r →
      ‖Rh u-Rh u'‖ ≤ B*|t^2| * |u-u'|)
    (hdiff : ∀ z, ‖z‖ < radius → DifferentiableAt ℝ (rescaledReturn A Q t ρ K H) z) :
    ∃ z : E × ℝ, ‖z‖ ≤ 1/16 ∧ rescaledReturn A Q t ρ K H z=z ∧
      ∃ L : (E × ℝ) →L[ℝ] (E × ℝ),
        HasFDerivAt (rescaledReturn A Q t ρ K H) L z ∧ ‖L‖ ≤ 1/2 := by
  obtain ⟨herr,hlip⟩ := nonlinear_return_errors A Q v t ρ a M B Ck Rk Ch Rh K H
    ht0 ht hB hQ hv hM hA hsmall hc hK hH hck hch hck0 hrk0 hrh0 hrk hrh
  exact perturbed_parabola_sink v M (rescaledReturn A Q t ρ K H) hv hM herr hlip hdiff

end NonlinearBridge1996

