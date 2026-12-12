import RWZ.HorizonLowerPropagationComparison

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_lower_energy_exponential_scale (s : ℂ) (A : ℝ) (q p : ℂ) :
    horizonLowerEnergy (Complex.exp (s*(A:ℂ))*q) (Complex.exp (s*(A:ℂ))*p) =
      Real.exp (2*s.re*A)*horizonLowerEnergy q p := by
  have he : (Real.exp (s.re*A))^2 = Real.exp (2*s.re*A) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simp only [horizon_lower_energy_norms,norm_mul,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_pow]
  rw [he]
  ring

theorem horizon_lower_out_state_error_nonnegative {A : ℝ} (hA : A < 0) (W : ℂ → ℂ) :
    0 ≤ horizonOutUniformStateError W A := by
  have hE := horizon_out_uniform_error_nonnegative W A
  have hr := horizon_out_spatial_buffer_positive hA
  unfold horizonOutUniformStateError
  positivity

/-- The actual uniform OUT rows give an explicit normalized energy at the
anchor. The ordinary derivative row is used; no initial energy is assumed. -/
theorem horizon_lower_out_anchor_energy (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖) :
    horizonLowerEnergy (canonicalHorizon d (-s) A) (deriv (canonicalHorizon d (-s)) A/(-s)) ≤
      Real.exp (-2*s.re*A)*(3+horizonOutUniformStateError W A)^2 := by
  let u := canonicalHorizon d (-s) A
  let v := deriv (canonicalHorizon d (-s)) A
  let B := Complex.exp (s*(A:ℂ))*u
  let P := Complex.exp (s*(A:ℂ))*(v/(-s))
  let C := horizonOutUniformStateError W A
  have hC : 0 ≤ C := horizon_lower_out_state_error_nonnegative hA W
  have hR : 0 < ‖s‖ := by rw [hs]; positivity
  have hR1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans hlarge
  have hE : horizonOutUniformError W A ≤ ‖s‖ := (le_max_right _ _).trans hlarge
  have hb := horizon_canonical_out_uniform_left d W hW hdw A hA n hs hlarge A le_rfl
  have hB : ‖B‖ ≤ 2 := by
    have hh := norm_sub_norm_le B (1:ℂ)
    rw [norm_one] at hh
    have hd : horizonOutUniformError W A/‖s‖ ≤ 1 := (div_le_one hR).mpr hE
    linarith [hb.1]
  have hP : ‖P‖ ≤ 1+C := by
    have hh := norm_sub_norm_le (Complex.exp (s*(A:ℂ))*v) (-s)
    rw [norm_neg,sub_neg_eq_add] at hh
    have hv : ‖Complex.exp (s*(A:ℂ))*v‖ ≤ ‖s‖+C := by linarith [hb.2]
    dsimp only [P]
    rw [←mul_div_assoc,norm_div,norm_neg]
    calc
      _ ≤ (‖s‖+C)/‖s‖ := div_le_div_of_nonneg_right hv hR.le
      _ = 1+C/‖s‖ := by rw [add_div,div_self hR.ne']
      _ ≤ _ := add_le_add_left (div_le_self hC hR1) 1
  have hBP : horizonLowerEnergy B P ≤ (3+C)^2 := by
    rw [horizon_lower_energy_norms]
    nlinarith [norm_nonneg B,norm_nonneg P]
  have he : horizonLowerEnergy u (v/(-s)) = Real.exp (-2*s.re*A)*horizonLowerEnergy B P := by
    have hback (q : ℂ) : Complex.exp ((-s)*(A:ℂ))*(Complex.exp (s*(A:ℂ))*q) = q := by
      rw [←mul_assoc,←Complex.exp_add]
      simp
    have hscale := horizon_lower_energy_exponential_scale (-s) A B P
    rw [show Complex.exp ((-s)*(A:ℂ))*B = u from hback u,
      show Complex.exp ((-s)*(A:ℂ))*P = v/(-s) from hback (v/(-s))] at hscale
    simpa only [Complex.neg_re,mul_neg,neg_mul] using hscale
  rw [he]
  exact mul_le_mul_of_nonneg_left hBP (Real.exp_pos _).le

end RWZ
