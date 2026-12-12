import RWZ.ComplexHorizonState

namespace RWZ
open Set MeasureTheory Filter
open scoped Topology

theorem complex_horizon_envelope_error {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (X : ℝ) :
    ‖complexHorizonEnvelope V z X-1‖ ≤
      ((1-potentialMass V/‖z‖)⁻¹/‖z‖)*potentialMass V := by
  have hc := complex_horizon_envelope_control hz hz0 hV hs
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hA : 0 ≤ (1-potentialMass V/‖z‖)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt ((div_lt_one hn).mpr hs)))
  rw [complex_horizon_envelope_equation hz hz0 hV hs X,add_sub_cancel_left]
  exact ((complex_horizon_operator_control hz hz0 hA hV hc.1 hc.2).1 X).2

theorem complex_horizon_flux_integral (V : ℝ → ℝ) (z : ℂ) (X : ℝ) :
    complexHorizonFlux V z X = ∫ u in Iic X,
      Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u := by
  unfold complexHorizonFlux
  rw [←integral_const_mul]
  congr 1
  funext u
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem complex_horizon_flux_bound {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (X : ℝ) :
    ‖complexHorizonFlux V z X‖ ≤ (1-potentialMass V/‖z‖)⁻¹*potentialMass V := by
  let A := (1-potentialMass V/‖z‖)⁻¹
  have hc := complex_horizon_envelope_control hz hz0 hV hs
  have hq := complex_horizon_density_integrable hz hz0 hV hs
  have hi : IntegrableOn (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u) (Iic X) := by
    have he : (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u) =
        (fun u : ℝ => Complex.exp (-2*z*(X:ℂ))*(Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)) := by
      funext u
      rw [←mul_assoc,←Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [he]
    exact (complex_horizon_weighted_density_integrable hz hz0 hV hs X).const_mul _
  rw [complex_horizon_flux_integral]
  calc
    _ ≤ ∫ u in Iic X, ‖Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, ‖complexHorizonDensity V z u‖ := by
      apply integral_mono_ae hi.norm hq.norm.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (complex_horizon_damping_bound hz (sub_nonneg.mpr hu))
    _ ≤ ∫ u, ‖complexHorizonDensity V z u‖ :=
      setIntegral_le_integral hq.norm (Eventually.of_forall (fun u => norm_nonneg _))
    _ ≤ ∫ u, A*|V u| := by
      apply integral_mono hq.norm (hV.abs.const_mul A)
      intro u
      dsimp [complexHorizonDensity]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (hc.2 u) (abs_nonneg _)
    _ = A*potentialMass V := integral_const_mul _ _

theorem complex_horizon_flux_atBot {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) :
    Tendsto (complexHorizonFlux V z) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℂ := fun X => (Iic X).indicator
    (fun u => Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u)
  have hq := complex_horizon_density_integrable hz hz0 hV hs
  have hm (X : ℝ) : AEStronglyMeasurable (F X) := by
    have he : Continuous (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hb (X u : ℝ) : ‖F X u‖ ≤ ‖complexHorizonDensity V z u‖ := by
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (complex_horizon_damping_bound hz (sub_nonneg.mpr hu))
    · rw [indicator_of_not_mem hu]
      simpa using norm_nonneg (complexHorizonDensity V z u)
  have hl (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot u] with X hX
    dsimp [F]
    exact (indicator_of_not_mem (show u ∉ Iic X from not_le.mpr hX) _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun u => ‖complexHorizonDensity V z u‖)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    hq.norm (Eventually.of_forall hl)
  simp only [integral_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun X => by
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,complex_horizon_flux_integral])

theorem complex_horizon_in_derivative_unit_boundary {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) :
    Tendsto (fun X => deriv (complexHorizonIN V z) X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1) := by
  have ht := (complex_horizon_envelope_atBot hz hz0 hV hs).add
    ((complex_horizon_flux_atBot hz hz0 hV hs).div_const z)
  simp only [zero_div,add_zero] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(complex_horizon_in_derivative hz hz0 hV hs hVc X).deriv]
  unfold complexHorizonINprime
  field_simp
  <;> ring

theorem complex_horizon_in_derivative_error {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) (X : ℝ) :
    ‖deriv (complexHorizonIN V z) X/(z*Complex.exp (z*(X:ℂ)))-1‖ ≤
      2*((1-potentialMass V/‖z‖)⁻¹/‖z‖)*potentialMass V := by
  rw [(complex_horizon_in_derivative hz hz0 hV hs hVc X).deriv]
  have he : complexHorizonINprime V z X/(z*Complex.exp (z*(X:ℂ)))-1 =
      (complexHorizonEnvelope V z X-1)+complexHorizonFlux V z X/z := by
    unfold complexHorizonINprime
    field_simp
    <;> ring
  rw [he]
  calc
    _ ≤ ‖complexHorizonEnvelope V z X-1‖+‖complexHorizonFlux V z X/z‖ := norm_add_le _ _
    _ ≤ ((1-potentialMass V/‖z‖)⁻¹/‖z‖)*potentialMass V+
        ((1-potentialMass V/‖z‖)⁻¹*potentialMass V)/‖z‖ := by
      rw [norm_div]
      exact add_le_add (complex_horizon_envelope_error hz hz0 hV hs X)
        (div_le_div_of_nonneg_right (complex_horizon_flux_bound hz hz0 hV hs X) (norm_nonneg _))
    _ = _ := by ring

theorem physical_complex_horizon_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (z : ℂ) (hz : 0 < z.re) (hs : potentialMass (physicalPotential p ell) < ‖z‖) :
    (∀ X, HasDerivAt (deriv (complexHorizonIN (physicalPotential p ell) z))
      ((z^2+(physicalPotential p ell X:ℂ))*complexHorizonIN (physicalPotential p ell) z X) X) ∧
    Tendsto (fun X => deriv (complexHorizonIN (physicalPotential p ell) z) X/
      (z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact ⟨complex_horizon_in_second_derivative hz.le hz0 hi hs hc,
    complex_horizon_in_derivative_unit_boundary hz.le hz0 hi hs hc⟩
end RWZ
