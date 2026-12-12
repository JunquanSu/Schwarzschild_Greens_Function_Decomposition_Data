import RWZ.ExteriorJostControls

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric
open scoped Topology

theorem flux_holomorphic {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    DifferentiableOn ℂ (fun z => flux W z x) complexHorizonHalfPlane := by
  intro z hz
  let d := z.re/2
  have hd : 0 < d := by dsimp [d]; change 0 < z.re at hz; linarith
  let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const continuous_norm)
  have hzU : z ∈ U := by
    refine ⟨hz,?_⟩
    have hh := Complex.re_le_norm z
    dsimp [d]
    change 0 < z.re at hz
    linarith
  obtain ⟨r,hr,hballU⟩ := complex_horizon_buffered_ball hU hzU
  have hball : closedBall z (2*r) ⊆ complexHorizonHalfPlane := fun v hv => (hballU hv).1
  let F : ℂ → ℝ → ℂ := fun v => (Iic x).indicator
    (fun u => Complex.exp (-2*v*(x-u:ℝ))*density W v u)
  let A := Real.exp (mass W/d)
  have hm (v : ℂ) (hv : v ∈ complexHorizonHalfPlane) : AEStronglyMeasurable (F v) := by
    have hv0 : v ≠ 0 := by intro he; simp [complexHorizonHalfPlane,he] at hv
    exact (((show Continuous (fun u : ℝ => Complex.exp (-2*v*(x-u:ℝ))) by fun_prop).aestronglyMeasurable).mul
      (density_integrable hv.le hv0 hi hc).aestronglyMeasurable).indicator measurableSet_Iic
  have hdiff (u : ℝ) : DifferentiableOn ℂ (fun v => F v u) complexHorizonHalfPlane := by
    by_cases hu : u ∈ Iic x
    · simp only [F,indicator_of_mem hu,density]
      simpa only [mul_assoc] using ((by fun_prop : DifferentiableOn ℂ (fun v => Complex.exp (-2*v*(x-u:ℝ))) _).mul
        (differentiableOn_const (W u))).mul (envelope_holomorphic hi hc u)
    · simp only [F,indicator_of_not_mem hu]
      exact differentiableOn_const (0:ℂ)
  have hb (v : ℂ) (hv : v ∈ closedBall z (2*r)) (u : ℝ) : ‖F v u‖ ≤ A*‖W u‖ := by
    have hvre : 0 < v.re := (hballU hv).1
    have hvn : d ≤ ‖v‖ := (hballU hv).2.le
    have hv0 : v ≠ 0 := by intro he; simp [he] at hvre
    have he : ‖envelope W v u‖ ≤ A :=
      (envelope_uniform_bound hvre.le hv0 hi hc u).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (mass_nonneg W) hd hvn))
    by_cases hu : u ∈ Iic x
    · simp only [F,indicator_of_mem hu,density,norm_mul]
      calc
        _ ≤ 1*(‖W u‖*A) := mul_le_mul
          (complex_horizon_damping_bound hvre.le (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity) (by norm_num)
        _ = _ := by ring
    · simp only [F,indicator_of_not_mem hu,norm_zero]
      positivity
  have hh := complex_horizon_integral_differentiable complex_horizon_halfplane_open hr hball
    hm hdiff (hi.norm.const_mul A) hb
  have he : (fun v => ∫ u, F v u) = (fun v => flux W v x) := by
    funext v
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,flux_integral]
  rw [he] at hh
  exact hh.differentiableWithinAt

theorem wave_prime_holomorphic {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    DifferentiableOn ℂ (fun z => wavePrime W z x) complexHorizonHalfPlane := by
  unfold wavePrime
  exact (by fun_prop : DifferentiableOn ℂ (fun z => Complex.exp (z*(x:ℂ))) _).mul
    ((differentiableOn_id.mul (envelope_holomorphic hi hc x)).add (flux_holomorphic hi hc x))

def rayDampingDomain (σ : ℝ) : Set ℂ := {s | 0 < (damping s σ).re}

theorem ray_damping_domain_open (σ : ℝ) : IsOpen (rayDampingDomain σ) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))

/-- Actual parameter holomorphy of both spatial state rows on the strict
damping domain. No continuation across its boundary is asserted here. -/
theorem outgoing_parameter_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    AnalyticOnNhd ℂ (fun s => outgoingJost p ell h σ s t) (rayDampingDomain σ) ∧
    AnalyticOnNhd ℂ (fun s => outgoingPrime p ell h σ s t) (rayDampingDomain σ) := by
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hz : DifferentiableOn ℂ (fun s => damping s σ) (rayDampingDomain σ) := by
    unfold damping
    fun_prop
  have hm : MapsTo (fun s => damping s σ) (rayDampingDomain σ) complexHorizonHalfPlane :=
    fun _ hs => hs
  constructor
  · apply DifferentiableOn.analyticOnNhd _ (ray_damping_domain_open σ)
    exact (by fun_prop : DifferentiableOn ℂ (fun s => Complex.exp (-s*(h:ℂ))) _).mul
      ((wave_holomorphic hi hc (-t)).comp hz hm)
  · apply DifferentiableOn.analyticOnNhd _ (ray_damping_domain_open σ)
    exact (by fun_prop : DifferentiableOn ℂ (fun s => -Complex.exp (-s*(h:ℂ))/speed σ) _).mul
      ((wave_prime_holomorphic hi hc (-t)).comp hz hm)

end RWZ.ExteriorJost
