import RWZ.HorizonJost

namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology

theorem horizon_flux_integral {ν : ℝ} {V : ℝ → ℝ} (X : ℝ) :
    horizonFlux V ν X = ∫ u in Iic X, exp (-ν*(X-u))*horizonDensity V ν u := by
  unfold horizonFlux
  rw [←integral_const_mul]
  congr 1
  funext u
  rw [←mul_assoc,←exp_add]
  congr 2
  ring

/-- The actual derivative flux is nonnegative and bounded by the L1 mass
of the constructed density. This does not differentiate a remainder. -/
theorem horizon_flux_bounds {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (X : ℝ) :
    0 ≤ horizonFlux V ν X ∧ horizonFlux V ν X ≤
      (1-potentialMass V/ν)⁻¹*potentialMass V := by
  have hc := horizon_envelope_control hν hV hpos hsmall
  have hq := horizon_density_integrable hν hV hpos hsmall
  have hqp (u : ℝ) : 0 ≤ horizonDensity V ν u :=
    mul_nonneg (hpos u) (by linarith [(hc.2 u).1])
  have hi : IntegrableOn (fun u => exp (-ν*(X-u))*horizonDensity V ν u) (Iic X) := by
    have hw := (horizon_weighted_density_integrable hν hV hpos hsmall X).const_mul (exp (-ν*X))
    have he : (fun u => exp (-ν*(X-u))*horizonDensity V ν u) =
        (fun u => exp (-ν*X)*(exp (ν*u)*horizonDensity V ν u)) := by
      funext u
      rw [←mul_assoc,←exp_add]
      congr 2
      ring
    rw [he]
    exact hw
  rw [horizon_flux_integral]
  constructor
  · exact integral_nonneg (fun u => mul_nonneg (exp_pos _).le (hqp u))
  · calc
      _ ≤ ∫ u in Iic X, horizonDensity V ν u := by
        apply integral_mono_ae hi hq.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
        change u ≤ X at hu
        exact mul_le_of_le_one_left (hqp u) (exp_le_one_iff.mpr (by nlinarith))
      _ ≤ ∫ u, horizonDensity V ν u := setIntegral_le_integral hq (Eventually.of_forall hqp)
      _ ≤ ∫ u, (1-potentialMass V/ν)⁻¹*|V u| := by
        apply integral_mono hq (hV.abs.const_mul _)
        intro u
        dsimp [horizonDensity]
        rw [abs_of_nonneg (hpos u),mul_comm]
        exact mul_le_mul_of_nonneg_right (hc.2 u).2 (hpos u)
      _ = _ := integral_const_mul _ _

theorem horizon_flux_large_bound {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hlarge : 2*potentialMass V ≤ ν) (X : ℝ) :
    0 ≤ horizonFlux V ν X ∧ horizonFlux V ν X ≤ 2*potentialMass V := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  have hsmall : potentialMass V < ν := by linarith
  have hb := horizon_flux_bounds hν hV hpos hsmall X
  have hh : potentialMass V/ν ≤ 1/2 := (div_le_iff₀ hν).mpr (by linarith)
  have hden : 0 < 1-potentialMass V/ν := by linarith
  have hinv : (1-potentialMass V/ν)⁻¹ ≤ 2 := by
    rw [←one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right hinv hQ)⟩

/-- The complete positive-axis radial state has a proved relative error.
The derivative estimate comes from the exact flux integral. -/
theorem horizon_in_derivative_relative_error {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hlarge : 2*potentialMass V ≤ ν) (hVc : Continuous V) (X : ℝ) :
    |deriv (horizonIN V ν) X/((ν/2)*exp (ν*X/2))-1| ≤
      6*potentialMass V/ν := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  have hsmall : potentialMass V < ν := by linarith
  rw [(horizon_in_derivative hν hV hpos hsmall hVc X).deriv]
  have he : horizonINprime V ν X/((ν/2)*exp (ν*X/2))-1 =
      (horizonEnvelope V ν X-1)+2*horizonFlux V ν X/ν := by
    unfold horizonINprime
    field_simp
    <;> ring
  rw [he]
  have hf := horizon_envelope_error hν hV hpos hlarge X
  have hg := horizon_flux_large_bound hν hV hpos hlarge X
  calc
    _ ≤ |horizonEnvelope V ν X-1|+|2*horizonFlux V ν X/ν| := abs_add _ _
    _ = |horizonEnvelope V ν X-1|+2*horizonFlux V ν X/ν := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hg.1) hν.le)]
    _ ≤ 2*potentialMass V/ν+2*(2*potentialMass V)/ν := by
      exact add_le_add hf (div_le_div_of_nonneg_right (by linarith) hν.le)
    _ = _ := by ring

/-- The derivative flux has its own horizon limit, proved by dominated
convergence of the actual one-sided integral. -/
theorem horizon_flux_atBot {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) :
    Tendsto (horizonFlux V ν) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun X => (Iic X).indicator
    (fun u => exp (-ν*(X-u))*horizonDensity V ν u)
  have hq := horizon_density_integrable hν hV hpos hsmall
  have hm (X : ℝ) : AEStronglyMeasurable (F X) := by
    have he : Continuous (fun u : ℝ => exp (-ν*(X-u))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hb (X u : ℝ) : ‖F X u‖ ≤ |horizonDensity V ν u| := by
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,abs_mul,abs_of_pos (exp_pos _)]
      change u ≤ X at hu
      exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith))
    · rw [indicator_of_not_mem hu]
      simpa using abs_nonneg (horizonDensity V ν u)
  have hl (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot u] with X hX
    dsimp [F]
    exact (indicator_of_not_mem (show u ∉ Iic X from not_le.mpr hX) _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun u => |horizonDensity V ν u|)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    hq.abs (Eventually.of_forall hl)
  simp only [integral_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun X => by
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,horizon_flux_integral])

theorem horizon_in_derivative_unit_boundary {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) :
    Tendsto (fun X => deriv (horizonIN V ν) X/((ν/2)*exp (ν*X/2))) atBot (𝓝 1) := by
  have h := (horizon_envelope_atBot hν hV hpos hsmall).add
    ((horizon_flux_atBot hν hV hpos hsmall).const_mul (2/ν))
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [] with X
  rw [(horizon_in_derivative hν hV hpos hsmall hVc X).deriv]
  unfold horizonINprime
  field_simp
  <;> ring
end RWZ
