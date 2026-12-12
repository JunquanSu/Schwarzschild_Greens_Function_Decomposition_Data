import RWZ.ComplexHorizonAnalytic
import RWZ.ComplexHorizonBoundary

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

theorem complex_horizon_flux_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (X : ℝ) :
    DifferentiableOn ℂ (fun z => complexHorizonFlux V z X) (complexHorizonDomain V) := by
  intro z hz
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  let d := (potentialMass V+‖z‖)/2
  have hd : 0 < d := by dsimp [d]; linarith [norm_nonneg z,hz.2]
  have hQd : potentialMass V < d := by dsimp [d]; linarith [hz.2]
  have hdz : d < ‖z‖ := by dsimp [d]; linarith [hz.2]
  let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const continuous_norm)
  obtain ⟨r,hr,hballU⟩ := complex_horizon_buffered_ball hU (show z ∈ U from ⟨hz.1,hdz⟩)
  have hball : closedBall z (2*r) ⊆ complexHorizonDomain V :=
    fun v hv => ⟨(hballU hv).1,hQd.trans (hballU hv).2⟩
  let F : ℂ → ℝ → ℂ := fun v => (Iic X).indicator
    (fun u => Complex.exp (-2*v*(X-u:ℝ))*complexHorizonDensity V v u)
  let A := (1-potentialMass V/d)⁻¹
  have hm (v : ℂ) (hv : v ∈ complexHorizonDomain V) : AEStronglyMeasurable (F v) := by
    have hv0 : v ≠ 0 := by intro he; simp [complexHorizonDomain,he] at hv
    have hq := complex_horizon_density_integrable hv.1.le hv0 hV hv.2
    have he : Continuous (fun u : ℝ => Complex.exp (-2*v*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hdiff (u : ℝ) : DifferentiableOn ℂ (fun v => F v u) (complexHorizonDomain V) := by
    by_cases hu : u ∈ Iic X
    · simp only [F,indicator_of_mem hu,complexHorizonDensity]
      exact ((by fun_prop : DifferentiableOn ℂ (fun v : ℂ => Complex.exp (-2*v*(X-u:ℝ))) _).mul
        ((differentiableOn_const (V u:ℂ)).mul (complex_horizon_envelope_holomorphic hV u)))
    · simp only [F,indicator_of_not_mem hu]
      exact differentiableOn_const (0:ℂ)
  have hb (v : ℂ) (hv : v ∈ closedBall z (2*r)) (u : ℝ) : ‖F v u‖ ≤ A*|V u| := by
    have hvD := hball hv
    have hv0 : v ≠ 0 := by intro he; simp [complexHorizonDomain,he] at hvD
    have hvn : d ≤ ‖v‖ := (hballU hv).2.le
    have hden : 0 < 1-potentialMass V/d := by have hh := (div_lt_one hd).mpr hQd; linarith
    have hr : potentialMass V/‖v‖ ≤ potentialMass V/d := div_le_div_of_nonneg_left hQ hd hvn
    have hA : (1-potentialMass V/‖v‖)⁻¹ ≤ A := by
      dsimp [A]
      simpa only [one_div] using (one_div_le_one_div_of_le hden
        (show 1-potentialMass V/d ≤ 1-potentialMass V/‖v‖ by linarith))
    have hc := ((complex_horizon_envelope_control hvD.1.le hv0 hV hvD.2).2 u).trans hA
    have hAnon : 0 ≤ A := inv_nonneg.mpr hden.le
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,norm_mul]
      calc
        _ ≤ ‖complexHorizonDensity V v u‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (complex_horizon_damping_bound hvD.1.le (sub_nonneg.mpr hu))
        _ ≤ A*|V u| := by
          dsimp [complexHorizonDensity]
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    · rw [indicator_of_not_mem hu,norm_zero]
      exact mul_nonneg hAnon (abs_nonneg _)
  have hh := complex_horizon_integral_differentiable (complex_horizon_domain_open V) hr hball
    hm hdiff (hV.abs.const_mul A) hb
  have he : (fun v => ∫ u, F v u) = (fun v => complexHorizonFlux V v X) := by
    funext v
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,complex_horizon_flux_integral]
  rw [he] at hh
  exact hh.differentiableWithinAt

theorem complex_horizon_inprime_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (X : ℝ) :
    DifferentiableOn ℂ (fun z => complexHorizonINprime V z X) (complexHorizonDomain V) := by
  exact (by fun_prop : DifferentiableOn ℂ (fun z => Complex.exp (z*(X:ℂ))) _).mul
    (((differentiableOn_id).mul (complex_horizon_envelope_holomorphic hV X)).add
      (complex_horizon_flux_holomorphic hV X))

theorem complex_horizon_derivative_holomorphic {V : ℝ → ℝ} (hV : Integrable V)
    (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun z => deriv (complexHorizonIN V z) X) (complexHorizonDomain V) := by
  intro z hz
  have hh := (complex_horizon_inprime_holomorphic hV X).differentiableAt
    ((complex_horizon_domain_open V).mem_nhds hz)
  have he : (fun v => deriv (complexHorizonIN V v) X) =ᶠ[𝓝 z]
      (fun v => complexHorizonINprime V v X) := by
    filter_upwards [(complex_horizon_domain_open V).mem_nhds hz] with v hv
    have hv0 : v ≠ 0 := by intro h; simp [complexHorizonDomain,h] at hv
    exact (complex_horizon_in_derivative hv.1.le hv0 hV hv.2 hVc X).deriv
  exact (hh.hasDerivAt.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

theorem physical_complex_horizon_full_state_holomorphic (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    AnalyticOnNhd ℂ (fun z => (complexHorizonIN (physicalPotential p ell) z X,
      deriv (complexHorizonIN (physicalPotential p ell) z) X))
      (complexHorizonDomain (physicalPotential p ell)) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact ((complex_horizon_in_holomorphic hi X).prodMk
    (complex_horizon_derivative_holomorphic hi hc X)).analyticOnNhd
      (complex_horizon_domain_open _)
end RWZ
