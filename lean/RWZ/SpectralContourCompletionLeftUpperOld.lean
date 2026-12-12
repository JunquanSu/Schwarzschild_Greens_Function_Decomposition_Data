import RWZ.SpectralContourCompletionLeftReflected

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory ExteriorJost ActualFiniteSpectralContour
open scoped Topology Interval

/-- The older mass-domain quotient and the actual all-UHP kernel use
the SAME canonical IN/UP values. The mass condition here is only used
to consume the old high-frequency circle theorem, not as a new physical
construction-domain restriction. -/
theorem actual_upper_old_kernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hi : 0<k.im)
    (hQ : potentialMass (physicalPotential p ell)<‖k‖) :
    upperIntegrand p ell hell T X Y k=
      Complex.exp (-I*k*(T:ℂ))*upperUnitJostGreen
        (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 k X Y := by
  have hk0 : k≠0 := by intro he;rw [he] at hi;simp at hi
  let σ : ℝ := if 0≤k.re then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by unfold σ;split_ifs <;> simp
  have hd : 0≤σ*k.re := by
    unfold σ;split_ifs with he
    · simpa using he
    · simp only [neg_one_mul];linarith
  have hs : 0<(-I*k).re := by simpa using hi
  have hD : 0≤(damping (-I*k) σ).re := by
    have he : (damping (-I*k) σ).re=σ*k.re := by simp [damping,speed,Complex.mul_re,Complex.mul_im];ring
    rw [he];exact hd
  have hU : upperIntegrand p ell hell T X Y k=integrand p ell hell σ T X Y k :=
    (actual_upper_integrand_eq p ell hell T X Y hi).trans
      (actual_integrand_upper_same p ell hell 1 σ T X Y hi)
  rw [hU]
  unfold integrand
  rw [SpectralContourRefinement.actual_closed_bank_kernel p ell hell hσ hk0 hd,
    ContinuedUP.green_UHP_eq p ell hell hσ hs hD X Y]
  congr 1
  unfold upperUnitJostGreen
  rw [dif_pos ⟨hi,hQ⟩]
  rfl

end RWZ.SpectralContourCompletion
