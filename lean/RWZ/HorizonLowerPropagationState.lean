import RWZ.HorizonLowerPropagationAnchor

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLowerStateBound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ) (A : ℝ) : ℝ :=
  (3+horizonOutUniformStateError W A)*Real.exp (potentialMass d.V/2)

theorem horizon_lower_state_bound_ge_two (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    {A : ℝ} (hA : A < 0) : 2 ≤ horizonLowerStateBound d W A := by
  have hC := horizon_lower_out_state_error_nonnegative hA W
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have he : 1 ≤ Real.exp (potentialMass d.V/2) := Real.one_le_exp (by positivity)
  dsimp [horizonLowerStateBound]
  nlinarith

/-- Both ordinary state rows of the actual continued horizon OUT family
at every real X>=A. Growth is controlled by Re(s), uniformly at endcaps. -/
theorem horizon_lower_out_state_right (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hre : 0 ≤ s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖) (X : ℝ) (hAX : A ≤ X) :
    ‖canonicalHorizon d (-s) X‖ ≤ horizonLowerStateBound d W A*Real.exp (s.re*(X-2*A)) ∧
      ‖deriv (canonicalHorizon d (-s)) X/s‖ ≤ horizonLowerStateBound d W A*Real.exp (s.re*(X-2*A)) := by
  let C := horizonOutUniformStateError W A
  let K := 3+C
  have hC : 0 ≤ C := horizon_lower_out_state_error_nonnegative hA W
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hR : 0 < ‖s‖ := by rw [hs]; positivity
  have hs0 : s ≠ 0 := norm_pos_iff.mp hR
  have hR1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans hlarge
  have ha := horizon_lower_out_anchor_energy d W hW hdw A hA n hs hlarge
  have hg := horizon_lower_canonical_energy_growth d hVi (s := -s) (neg_ne_zero.mpr hs0) A X hAX
  simp only [Complex.neg_re,abs_neg,abs_of_nonneg hre,norm_neg] at hg
  have henergy : horizonLowerEnergy (canonicalHorizon d (-s) X)
      (deriv (canonicalHorizon d (-s)) X/(-s)) ≤ K^2*Real.exp (2*s.re*(X-2*A)+potentialMass d.V) := by
    apply hg.trans
    calc
      _ ≤ (Real.exp (-2*s.re*A)*K^2)*Real.exp (2*s.re*(X-A)+potentialMass d.V/‖s‖) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      _ = K^2*Real.exp (2*s.re*(X-2*A)+potentialMass d.V/‖s‖) := by
        rw [show (Real.exp (-2*s.re*A)*K^2)*Real.exp (2*s.re*(X-A)+potentialMass d.V/‖s‖) =
          K^2*(Real.exp (-2*s.re*A)*Real.exp (2*s.re*(X-A)+potentialMass d.V/‖s‖)) by ring,
          ←Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add_left (div_le_self hQ hR1) _)) (sq_nonneg _)
  let B := horizonLowerStateBound d W A*Real.exp (s.re*(X-2*A))
  have hB : 0 ≤ B := by
    have hh := horizon_lower_state_bound_ge_two d W hA
    dsimp [B]
    positivity
  have hBsq : B^2 = K^2*Real.exp (2*s.re*(X-2*A)+potentialMass d.V) := by
    have he1 : (Real.exp (potentialMass d.V/2))^2 = Real.exp (potentialMass d.V) := by
      rw [pow_two,←Real.exp_add]; congr 1; ring
    have he2 : (Real.exp (s.re*(X-2*A)))^2 = Real.exp (2*s.re*(X-2*A)) := by
      rw [pow_two,←Real.exp_add]; congr 1; ring
    dsimp [B,horizonLowerStateBound]
    rw [mul_pow,mul_pow,he1,he2,mul_assoc,←Real.exp_add]
    congr 2
    ring
  rw [horizon_lower_energy_norms,←hBsq] at henergy
  constructor
  · change ‖canonicalHorizon d (-s) X‖ ≤ B
    nlinarith [sq_nonneg ‖deriv (canonicalHorizon d (-s)) X/(-s)‖,norm_nonneg (canonicalHorizon d (-s) X)]
  · have hp : ‖deriv (canonicalHorizon d (-s)) X/(-s)‖ ≤ B := by
      nlinarith [sq_nonneg ‖canonicalHorizon d (-s) X‖,norm_nonneg (deriv (canonicalHorizon d (-s)) X/(-s))]
    simpa only [norm_div,norm_neg] using hp

/-- An all-real observer bound. The left branch is the actual analytic
series; the right branch is the actual ODE-propagated state. -/
theorem horizon_lower_out_value_global (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hre : 0 ≤ s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖) (X : ℝ) :
    ‖canonicalHorizon d (-s) X‖ ≤
      horizonLowerStateBound d W A*Real.exp (s.re*(|X-A|-A)) := by
  by_cases hXA : X ≤ A
  · have hR : 0 < ‖s‖ := by rw [hs]; positivity
    have he := (horizon_canonical_out_uniform_left d W hW hdw A hA n hs hlarge X hXA).1
    have hER : horizonOutUniformError W A/‖s‖ ≤ 1 :=
      (div_le_one hR).mpr ((le_max_right _ _).trans hlarge)
    have hn : ‖Complex.exp (s*(X:ℂ))*canonicalHorizon d (-s) X‖ ≤ 2 := by
      have hh := norm_sub_norm_le (Complex.exp (s*(X:ℂ))*canonicalHorizon d (-s) X) (1:ℂ)
      rw [norm_one] at hh
      linarith
    have hu : canonicalHorizon d (-s) X =
        Complex.exp ((-s)*(X:ℂ))*(Complex.exp (s*(X:ℂ))*canonicalHorizon d (-s) X) := by
      rw [←mul_assoc,←Complex.exp_add]
      simp
    rw [hu,norm_mul,Complex.norm_exp]
    have hreX : ((-s)*(X:ℂ)).re = -s.re*X := by simp [Complex.mul_re]
    rw [hreX,abs_of_nonpos (sub_nonpos.mpr hXA)]
    have hex : -s.re*X = s.re*(-(X-A)-A) := by ring
    rw [hex]
    calc
      _ ≤ Real.exp (s.re*(-(X-A)-A))*2 := mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
      _ = 2*Real.exp (s.re*(-(X-A)-A)) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (horizon_lower_state_bound_ge_two d W hA)
        (Real.exp_pos _).le
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hXA))]
    have hh := (horizon_lower_out_state_right d W hW hdw hVi A hA n hs hre hlarge X (le_of_not_ge hXA)).1
    convert hh using 1 <;> ring

end RWZ
