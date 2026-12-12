import RWZ.ComplexHorizonHolomorphy

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

theorem complex_horizon_buffered_ball {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall z (2*r) ⊆ U := by
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨e/4,by linarith,?_⟩
  exact (closedBall_subset_ball (by linarith : 2*(e/4) < e)).trans heU

theorem complex_horizon_term_uniform_bound {V : ℝ → ℝ} {z : ℂ} {d : ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hd : 0 < d) (hzn : d ≤ ‖z‖) (n : ℕ) (X : ℝ) :
    ‖complexHorizonTerm V z n X‖ ≤ (potentialMass V/d)^n := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  apply ((complex_horizon_term_control hz hz0 hV n).2 X).trans
  exact pow_le_pow_left₀ (div_nonneg hQ (norm_nonneg _))
    (div_le_div_of_nonneg_left hQ hd hzn) n

/-- Each actual finite Neumann iterate is holomorphic on the entire damping
half-plane. Integrating its parameter derivative is justified from Cauchy
bounds and measurable difference quotients; it is not an input premise. -/
theorem complex_horizon_term_holomorphic {V : ℝ → ℝ} (hV : Integrable V) :
    ∀ n X, DifferentiableOn ℂ (fun z => complexHorizonTerm V z n X) complexHorizonHalfPlane := by
  intro n
  induction n with
  | zero => intro X; exact differentiableOn_const (1:ℂ)
  | succ n ih =>
    intro X z hz
    have hzre : 0 < z.re := hz
    let d := z.re/2
    have hd : 0 < d := by dsimp [d]; linarith
    let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const continuous_norm)
    have hzU : z ∈ U := by
      refine ⟨hzre,?_⟩
      have hh := Complex.re_le_norm z
      dsimp [d]
      linarith
    obtain ⟨r,hr,hballU⟩ := complex_horizon_buffered_ball hU hzU
    have hball : closedBall z (2*r) ⊆ complexHorizonHalfPlane := fun v hv => (hballU hv).1
    let F : ℂ → ℝ → ℂ := fun v u => complexHorizonKernel v X u*(V u:ℂ)*complexHorizonTerm V v n u
    let A := (potentialMass V/d)^n/d
    have hm (v : ℂ) (hv : v ∈ complexHorizonHalfPlane) : AEStronglyMeasurable (F v) := by
      have hv0 : v ≠ 0 := by intro he; simp [complexHorizonHalfPlane,he] at hv
      exact (((complex_horizon_kernel_continuous_right v X).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable)).mul
        (complex_horizon_term_control hv.le hv0 hV n).1.aestronglyMeasurable)
    have hdiff (u : ℝ) : DifferentiableOn ℂ (fun v => F v u) complexHorizonHalfPlane :=
      ((complex_horizon_kernel_parameter_differentiable X u).mul (differentiableOn_const (V u:ℂ))).mul (ih u)
    have hb (v : ℂ) (hv : v ∈ closedBall z (2*r)) (u : ℝ) : ‖F v u‖ ≤ A*|V u| := by
      have hvre : 0 < v.re := (hballU hv).1
      have hvn : d ≤ ‖v‖ := (hballU hv).2.le
      have hv0 : v ≠ 0 := by intro he; simp [he] at hvre
      have hk : ‖complexHorizonKernel v X u‖ ≤ 1/d :=
        (complex_horizon_kernel_bound hvre.le hv0 X u).trans (one_div_le_one_div_of_le hd hvn)
      have hq : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
      dsimp [F]
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ((1/d)*|V u|)*(potentialMass V/d)^n := mul_le_mul
          (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
          (complex_horizon_term_uniform_bound hvre.le hv0 hV hd hvn n u) (norm_nonneg _) (by positivity)
        _ = A*|V u| := by dsimp [A]; ring
    exact (complex_horizon_integral_differentiable complex_horizon_halfplane_open hr hball
      hm hdiff (hV.abs.const_mul A) hb).differentiableWithinAt

/-- Local uniform convergence of the actual Neumann sum proves parameter
holomorphy, rather than assuming the parameter dependence of a solution. -/
theorem complex_horizon_envelope_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (X : ℝ) :
    DifferentiableOn ℂ (fun z => complexHorizonEnvelope V z X) (complexHorizonDomain V) := by
  intro z hz
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  let d := (potentialMass V+‖z‖)/2
  have hd : 0 < d := by dsimp [d]; linarith [norm_nonneg z,hz.2]
  have hQd : potentialMass V < d := by dsimp [d]; linarith [hz.2]
  have hdz : d < ‖z‖ := by dsimp [d]; linarith [hz.2]
  let U : Set ℂ := {v | 0 < v.re ∧ d < ‖v‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const continuous_norm)
  have hzU : z ∈ U := ⟨hz.1,hdz⟩
  have hr0 : 0 ≤ potentialMass V/d := div_nonneg hQ hd.le
  have hr1 : potentialMass V/d < 1 := (div_lt_one hd).mpr hQd
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).summable
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun v => complexHorizonTerm V v n X) U :=
    (complex_horizon_term_holomorphic hV n X).mono (fun v hv => hv.1)
  have hb (n : ℕ) (v : ℂ) (hv : v ∈ U) : ‖complexHorizonTerm V v n X‖ ≤ (potentialMass V/d)^n := by
    have hv0 : v ≠ 0 := by intro he; simp [U,he] at hv
    exact complex_horizon_term_uniform_bound hv.1.le hv0 hV hd hv.2.le n X
  have hh := Complex.differentiableOn_tsum_of_summable_norm hs hdiff hU hb
  exact (hh.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem complex_horizon_in_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (X : ℝ) :
    DifferentiableOn ℂ (fun z => complexHorizonIN V z X) (complexHorizonDomain V) := by
  exact (by fun_prop : DifferentiableOn ℂ (fun z => Complex.exp (z*(X:ℂ))) _).mul
    (complex_horizon_envelope_holomorphic hV X)

theorem physical_complex_horizon_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    AnalyticOnNhd ℂ (fun z => complexHorizonIN (physicalPotential p ell) z X)
      (complexHorizonDomain (physicalPotential p ell)) := by
  exact (complex_horizon_in_holomorphic (physical_potential_properties p ell hell).2.1 X).analyticOnNhd
    (complex_horizon_domain_open _)
end RWZ
