import RWZ.LowFrequencyAmplitudeNormalizationState

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_right_constant {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t=f 0 := by
  have hL : LipschitzOnWith (0:NNReal) f (Ici 0) :=
    (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt) (fun _ _ => by simp)
  have h := hL.dist_le_mul t ht 0 (by simp)
  simpa only [NNReal.coe_zero,zero_mul,dist_le_zero] using h

/-- Finite-ray Wronskian instrument for an actual zero RW solution.
The actual horizon polynomial supplies both ODE rows in the later consumer;
no matching constant or endpoint W is taken as a premise here. -/
theorem low_frequency_amplitude_normalization_wronskian_constant (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {h h1 : ℝ → ℂ}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt h (speed σ*h1 t) t)
    (hd1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt h1
      (speed σ*exteriorPotential .axial ell (exteriorRayPoint A 0 σ t)*h t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    h t*lowFrequencyAmplitudeNormalizationJ ell A σ t-
      lowFrequencyAmplitudeNormalizationY ell A σ t*h1 t =
    h 0*lowFrequencyAmplitudeNormalizationJ ell A σ 0-
      lowFrequencyAmplitudeNormalizationY ell A σ 0*h1 0 := by
  apply low_frequency_amplitude_right_constant _ ht
  intro u hu
  have hY := low_frequency_amplitude_normalization_state_rows ell hell hA hσ hu
  apply (((hd u hu).mul hY.2).sub (hY.1.mul (hd1 u hu))).congr_deriv
  ring

/-- The second-W flux term disappears for any horizon-like polynomial
solution with the proved leading order. The outgoing flux estimate is
actual; it was not supplied by a desired normalization hypothesis. -/
theorem low_frequency_amplitude_normalization_horizon_flux_zero (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {h : ℝ → ℂ} {a : ℂ}
    (hH : Tendsto (fun t => h t/(exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^(ell+1)) atTop (𝓝 a)) :
    Tendsto (fun t => h t*lowFrequencyAmplitudeVerticalZeroG ell A σ t/
      (speed σ*lowFrequencyAmplitudeVerticalM ell 0 A σ t)) atTop (𝓝 0) := by
  have h := (hH.mul (low_frequency_amplitude_normalization_weighted_flux_zero ell hell hA hσ)).div_const
    (speed σ*lowFrequencyActualUPConstant ell)
  simp only [mul_zero,zero_div] at h
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain :=
      Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
    have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ hZ).1
    rw [low_frequency_amplitude_normalization_zero_reference,
      show 2*ell+1=(ell+1)+ell by omega,pow_add]
    field_simp [hr,hv,hc]
    ring)

end RWZ
