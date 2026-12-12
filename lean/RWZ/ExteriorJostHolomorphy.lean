import RWZ.ExteriorJostIntegral
import RWZ.ComplexHorizonAnalytic

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric
open scoped Topology

theorem term_d_bound {W : ℝ → ℂ} {z : ℂ} {d : ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W)
    (hd : 0 < d) (hzn : d ≤ ‖z‖) (n : ℕ) (X : ℝ) :
    ‖term W z n X‖ ≤ (mass W/d)^n := by
  have hQ : 0 ≤ mass W := mass_nonneg W
  apply ((term_control hz hz0 hW n).2 X).trans
  exact pow_le_pow_left₀ (div_nonneg hQ (norm_nonneg _))
    (div_le_div_of_nonneg_left hQ hd hzn) n

/-- Each actual finite Neumann iterate is holomorphic on the entire damping
half-plane. Integrating its parameter derivative is justified from Cauchy
bounds and measurable difference quotients; it is not an input premise. -/
theorem term_holomorphic {W : ℝ → ℂ} (hW : Integrable W) :
    ∀ n X, DifferentiableOn ℂ (fun z => term W z n X) complexHorizonHalfPlane := by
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
    let F : ℂ → ℝ → ℂ := fun v u => complexHorizonKernel v X u*(W u:ℂ)*term W v n u
    let A := (mass W/d)^n/d
    have hm (v : ℂ) (hv : v ∈ complexHorizonHalfPlane) : AEStronglyMeasurable (F v) := by
      have hv0 : v ≠ 0 := by intro he; simp [complexHorizonHalfPlane,he] at hv
      exact (((complex_horizon_kernel_continuous_right v X).aestronglyMeasurable.mul
        hW.aestronglyMeasurable).mul
        (term_control hv.le hv0 hW n).1.aestronglyMeasurable)
    have hdiff (u : ℝ) : DifferentiableOn ℂ (fun v => F v u) complexHorizonHalfPlane :=
      ((complex_horizon_kernel_parameter_differentiable X u).mul (differentiableOn_const (W u:ℂ))).mul (ih u)
    have hb (v : ℂ) (hv : v ∈ closedBall z (2*r)) (u : ℝ) : ‖F v u‖ ≤ A*‖W u‖ := by
      have hvre : 0 < v.re := (hballU hv).1
      have hvn : d ≤ ‖v‖ := (hballU hv).2.le
      have hv0 : v ≠ 0 := by intro he; simp [he] at hvre
      have hk : ‖complexHorizonKernel v X u‖ ≤ 1/d :=
        (complex_horizon_kernel_bound hvre.le hv0 X u).trans (one_div_le_one_div_of_le hd hvn)
      have hq : 0 ≤ mass W := mass_nonneg W
      dsimp [F]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ ((1/d)*‖W u‖)*(mass W/d)^n := mul_le_mul
          (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
          (term_d_bound hvre.le hv0 hW hd hvn n u) (norm_nonneg _) (by positivity)
        _ = A*‖W u‖ := by dsimp [A]; ring
    exact (complex_horizon_integral_differentiable complex_horizon_halfplane_open hr hball
      hm hdiff (hW.norm.const_mul A) hb).differentiableWithinAt

theorem envelope_holomorphic {W : ℝ → ℂ} (hW : Integrable W) (hc : Continuous W) (x : ℝ) :
    DifferentiableOn ℂ (fun z => envelope W z x) complexHorizonHalfPlane := by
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
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun v => term W v n x) U :=
    (term_holomorphic hW n x).mono (fun v hv => hv.1)
  have hb (n : ℕ) (v : ℂ) (hv : v ∈ U) :
      ‖term W v n x‖ ≤ (mass W/d)^n/(n.factorial:ℝ) := by
    have hv0 : v ≠ 0 := by intro he; simp [U,he] at hv
    apply (term_uniform_bound hv.1.le hv0 hW hc n x).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by have := mass_nonneg W; positivity)
    exact div_le_div_of_nonneg_left (mass_nonneg W) hd hv.2.le
  have hh := Complex.differentiableOn_tsum_of_summable_norm
    (Real.summable_pow_div_factorial (mass W/d)) hdiff hU hb
  exact (hh.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem wave_holomorphic {W : ℝ → ℂ} (hW : Integrable W) (hc : Continuous W) (x : ℝ) :
    DifferentiableOn ℂ (fun z => wave W z x) complexHorizonHalfPlane :=
  (by fun_prop : DifferentiableOn ℂ (fun z => Complex.exp (z*(x:ℂ))) _).mul
    (envelope_holomorphic hW hc x)

end RWZ.ExteriorJost
