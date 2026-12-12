import RWZ.GreenKernelVolterraPhysical
import RWZ.ComplexHorizonStateAnalytic

/-! Parameter holomorphy of the SAME actual horizon Neumann sum throughout
Re(s)>0. Factorial compact-frequency majorants replace the old geometric
small-mass restriction. No replacement solution family is defined.
-/
namespace RWZ.GreenKernel.Volt.Hol
open Set Filter MeasureTheory Metric
open scoped Topology

theorem term_compact_bound {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) {d : ℝ} (hd : 0 < d)
    (hds : d ≤ ‖s‖) (n : ℕ) (X : ℝ) :
    ‖complexHorizonTerm V s n X‖ ≤ (potentialMass V/d)^n/(n.factorial:ℝ) := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  apply (term_uniform_bound hs hs0 hV hVc n X).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (div_nonneg hQ (norm_nonneg _))
    (div_le_div_of_nonneg_left hQ hd hds) n

theorem envelope_compact_bound {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) {d : ℝ} (hd : 0 < d)
    (hds : d ≤ ‖s‖) (X : ℝ) :
    ‖complexHorizonEnvelope V s X‖ ≤ Real.exp (potentialMass V/d) := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  exact (envelope_uniform_bound hs hs0 hV hVc X).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hQ hd hds))

theorem envelope_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) :
    DifferentiableOn ℂ (fun s => complexHorizonEnvelope V s X) complexHorizonHalfPlane := by
  intro s hs
  let d := s.re/2
  have hd : 0 < d := by dsimp [d]; linarith [show 0 < s.re from hs]
  let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const continuous_norm)
  have hsU : s ∈ U := by
    refine ⟨hs,?_⟩
    have hr := Complex.re_le_norm s
    dsimp [d]
    linarith [show 0 < s.re from hs]
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun v => complexHorizonTerm V v n X) U :=
    (complex_horizon_term_holomorphic hV n X).mono (fun v hv => hv.1)
  have hb (n : ℕ) (v : ℂ) (hv : v ∈ U) :
      ‖complexHorizonTerm V v n X‖ ≤ (potentialMass V/d)^n/(n.factorial:ℝ) := by
    have hv0 : v ≠ 0 := by intro he; simp [U,he] at hv
    exact term_compact_bound hV hVc hv.1.le hv0 hd hv.2.le n X
  have hh := Complex.differentiableOn_tsum_of_summable_norm
    (Real.summable_pow_div_factorial (potentialMass V/d)) hdiff hU hb
  exact (hh.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

theorem envelope_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => complexHorizonEnvelope V s X) complexHorizonHalfPlane :=
  (envelope_holomorphic hV hVc X).analyticOnNhd complex_horizon_halfplane_open

theorem in_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun s => complexHorizonIN V s X) complexHorizonHalfPlane :=
  (by fun_prop : DifferentiableOn ℂ (fun s => Complex.exp (s*(X:ℂ))) _).mul
    (envelope_holomorphic hV hVc X)

theorem in_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => complexHorizonIN V s X) complexHorizonHalfPlane :=
  (in_holomorphic hV hVc X).analyticOnNhd complex_horizon_halfplane_open

theorem flux_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun s => complexHorizonFlux V s X) complexHorizonHalfPlane := by
  intro s hs
  let d := s.re/2
  have hd : 0 < d := by dsimp [d]; linarith [show 0 < s.re from hs]
  let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const continuous_norm)
  have hsU : s ∈ U := by
    refine ⟨hs,?_⟩
    have hr := Complex.re_le_norm s
    dsimp [d]
    linarith [show 0 < s.re from hs]
  obtain ⟨r,hr,hballU⟩ := complex_horizon_buffered_ball hU hsU
  have hball : closedBall s (2*r) ⊆ complexHorizonHalfPlane := fun v hv => (hballU hv).1
  let F : ℂ → ℝ → ℂ := fun v => (Iic X).indicator
    (fun u => Complex.exp (-2*v*(X-u:ℝ))*complexHorizonDensity V v u)
  let A := Real.exp (potentialMass V/d)
  have hm (v : ℂ) (hv : v ∈ complexHorizonHalfPlane) :
      AEStronglyMeasurable (F v) := by
    have hv0 : v ≠ 0 := by intro he; simp [he,complexHorizonHalfPlane] at hv
    have hq := density_integrable hv.le hv0 hV hVc
    have he : Continuous (fun u : ℝ => Complex.exp (-2*v*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hdiff (u : ℝ) : DifferentiableOn ℂ (fun v => F v u) complexHorizonHalfPlane := by
    by_cases hu : u ∈ Iic X
    · simp only [F,indicator_of_mem hu,complexHorizonDensity]
      exact (by fun_prop : DifferentiableOn ℂ
        (fun v : ℂ => Complex.exp (-2*v*(X-u:ℝ))) _).mul
        ((differentiableOn_const (V u:ℂ)).mul (envelope_holomorphic hV hVc u))
    · simp only [F,indicator_of_not_mem hu]
      exact differentiableOn_const (0:ℂ)
  have hb (v : ℂ) (hv : v ∈ closedBall s (2*r)) (u : ℝ) :
      ‖F v u‖ ≤ A*|V u| := by
    have hvre : 0 < v.re := (hballU hv).1
    have hv0 : v ≠ 0 := by intro he; simp [he] at hvre
    have hc := envelope_compact_bound hV hVc hvre.le hv0 hd (hballU hv).2.le u
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,norm_mul]
      calc
        _ ≤ ‖complexHorizonDensity V v u‖ := mul_le_of_le_one_left (norm_nonneg _)
          (complex_horizon_damping_bound hvre.le (sub_nonneg.mpr hu))
        _ ≤ A*|V u| := by
          dsimp [complexHorizonDensity]
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    · rw [indicator_of_not_mem hu,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hh := complex_horizon_integral_differentiable complex_horizon_halfplane_open hr hball
    hm hdiff (hV.abs.const_mul A) hb
  have he : (fun v => ∫ u, F v u) = fun v => complexHorizonFlux V v X := by
    funext v
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,complex_horizon_flux_integral]
  rw [he] at hh
  exact hh.differentiableWithinAt

theorem inprime_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun s => complexHorizonINprime V s X) complexHorizonHalfPlane :=
  (by fun_prop : DifferentiableOn ℂ (fun s => Complex.exp (s*(X:ℂ))) _).mul
    ((differentiableOn_id.mul (envelope_holomorphic hV hVc X)).add (flux_holomorphic hV hVc X))

theorem derivative_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun s => deriv (complexHorizonIN V s) X) complexHorizonHalfPlane := by
  intro s hs
  have hh := (inprime_holomorphic hV hVc X).differentiableAt
    (complex_horizon_halfplane_open.mem_nhds hs)
  have he : (fun v => deriv (complexHorizonIN V v) X) =ᶠ[𝓝 s]
      (fun v => complexHorizonINprime V v X) := by
    filter_upwards [complex_horizon_halfplane_open.mem_nhds hs] with v hv
    have hv0 : v ≠ 0 := by intro he; simp [he,complexHorizonHalfPlane] at hv
    exact (in_derivative hv.le hv0 hV hVc X).deriv
  exact (hh.hasDerivAt.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

theorem full_state_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => (complexHorizonIN V s X,deriv (complexHorizonIN V s) X))
      complexHorizonHalfPlane :=
  ((in_holomorphic hV hVc X).prodMk (derivative_holomorphic hV hVc X)).analyticOnNhd
    complex_horizon_halfplane_open

theorem flux_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => complexHorizonFlux V s X) complexHorizonHalfPlane :=
  (flux_holomorphic hV hVc X).analyticOnNhd complex_horizon_halfplane_open

theorem derivative_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => deriv (complexHorizonIN V s) X) complexHorizonHalfPlane :=
  (derivative_holomorphic hV hVc X).analyticOnNhd complex_horizon_halfplane_open

end RWZ.GreenKernel.Volt.Hol

#print axioms RWZ.GreenKernel.Volt.Hol.envelope_holomorphic
#print axioms RWZ.GreenKernel.Volt.Hol.flux_holomorphic
#print axioms RWZ.GreenKernel.Volt.Hol.full_state_analytic
