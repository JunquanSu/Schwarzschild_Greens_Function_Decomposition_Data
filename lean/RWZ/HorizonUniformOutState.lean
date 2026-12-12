import RWZ.HorizonUniformOutPhysical

namespace RWZ
open Real Complex Set Filter
open scoped Topology

private theorem out_euler_zero (w : ℕ → ℂ) (s : ℂ) :
    physicalFrobeniusEulerSum w s 0 = physicalFrobeniusSum w s := by
  funext z
  simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]

/-- Exact normalized state identity for the actual convergent OUT series.
The spatial derivative here is the ordinary complex derivative, not an
independently postulated state row. -/
theorem horizon_out_normalized_state_identity {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (s : ℂ) (X : ℝ) (hX : X < 0) :
    Complex.exp (s*(X:ℂ))*physicalFrobeniusHorizonState (physicalTaylorCoeff W) (-s) X+s =
      -s*(physicalFrobeniusSum (physicalTaylorCoeff W) (-s) (-Complex.exp (X:ℂ))-1)+
        (-Complex.exp (X:ℂ))*deriv (physicalFrobeniusSum (physicalTaylorCoeff W) (-s))
          (-Complex.exp (X:ℂ)) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant hW hz
  have he := physical_frobenius_euler_derivative (physicalTaylorCoeff W) (-s) hC hR hw 0 hzR
  rw [out_euler_zero] at he
  unfold physicalFrobeniusHorizonState
  rw [←mul_assoc,←Complex.exp_add,show s*(X:ℂ)+(-s)*(X:ℂ) = 0 by ring,
    Complex.exp_zero,one_mul,out_euler_zero,←he]
  ring

/-- The derivative row is obtained from a proved error on a full buffered
complex disk, hence is uniform also near the imaginary-frequency boundary. -/
theorem horizon_out_series_state_bound {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0)
    (X : ℝ) (hX : X < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) {r : ℝ} (hr : 0 < r)
    (hbuffer : Real.exp X+2*r < 1) (hlarge1 : 1 ≤ ‖s‖)
    (hlarge : 8*horizonOutCoefficientMass W (Real.exp X+2*r) ≤ ‖s‖) :
    ‖Complex.exp (s*(X:ℂ))*physicalFrobeniusHorizonState (physicalTaylorCoeff W) (-s) X+s‖ ≤
      8*horizonOutCoefficientMass W (Real.exp X+2*r)*(1+1/r) := by
  let E := 8*horizonOutCoefficientMass W (Real.exp X+2*r)
  let z : ℂ := -Complex.exp (X:ℂ)
  have hz : ‖z‖ = Real.exp X := by simp [z,Complex.norm_exp]
  have hq1 : Real.exp X < 1 := Real.exp_lt_one_iff.mpr hX
  have hsn : 0 < ‖s‖ := by linarith
  have hE : 0 ≤ E := by
    dsimp [E,horizonOutCoefficientMass]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (by positivity))
  have hmono := horizon_out_coefficient_mass_mono hW (Real.exp_pos X).le
    (show Real.exp X ≤ Real.exp X+2*r by linarith) hbuffer
  have herr : ‖physicalFrobeniusSum (physicalTaylorCoeff W) (-s) z-1‖ ≤ E/‖s‖ := by
    apply (horizon_out_circle_series_error hW hW0 n hs (by rwa [hz])
      (by rw [hz]; exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hlarge)).trans
    rw [hz]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) hsn.le
  have hd : ‖deriv (physicalFrobeniusSum (physicalTaylorCoeff W) (-s)) z‖ ≤ (E/‖s‖)/r := by
    simpa only [hz] using horizon_out_circle_derivative_bound hW hW0 n hs (z := z) hr
      (by rwa [hz]) (by rwa [hz])
  rw [horizon_out_normalized_state_identity hW s X hX]
  change ‖-s*(physicalFrobeniusSum (physicalTaylorCoeff W) (-s) z-1)+
    z*deriv (physicalFrobeniusSum (physicalTaylorCoeff W) (-s)) z‖ ≤ E*(1+1/r)
  calc
    _ ≤ ‖-s*(physicalFrobeniusSum (physicalTaylorCoeff W) (-s) z-1)‖+
        ‖z*deriv (physicalFrobeniusSum (physicalTaylorCoeff W) (-s)) z‖ := norm_add_le _ _
    _ ≤ E+E/r := by
      apply add_le_add
      · rw [norm_mul,norm_neg]
        apply (mul_le_mul_of_nonneg_left herr (norm_nonneg s)).trans
        exact le_of_eq (mul_div_cancel₀ E hsn.ne')
      · rw [norm_mul,hz]
        calc
          _ ≤ (Real.exp X)*((E/‖s‖)/r) :=
            mul_le_mul_of_nonneg_left hd (Real.exp_pos X).le
          _ ≤ (E/‖s‖)/r := mul_le_of_le_one_left (by positivity) hq1.le
          _ ≤ E/r := div_le_div_of_nonneg_right (div_le_self hE hlarge1) hr.le
    _ = E*(1+1/r) := by ring

/-- Both rows of the globally propagated canonical OUT solution, under
primitive analytic input data and explicit frequency size conditions. -/
theorem horizon_canonical_out_state_bounds (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (X : ℝ) (hX : X < 0) {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    {r : ℝ} (hr : 0 < r) (hbuffer : Real.exp X+2*r < 1) (hlarge1 : 1 ≤ ‖s‖)
    (hlarge : 8*horizonOutCoefficientMass W (Real.exp X+2*r) ≤ ‖s‖) :
    ‖Complex.exp (s*(X:ℂ))*canonicalHorizon d (-s) X-1‖ ≤
        8*horizonOutCoefficientMass W (Real.exp X+2*r)/‖s‖ ∧
      ‖Complex.exp (s*(X:ℂ))*deriv (canonicalHorizon d (-s)) X+s‖ ≤
        8*horizonOutCoefficientMass W (Real.exp X+2*r)*(1+1/r) := by
  have hW0 : W 0 = 0 := by
    have hh := d.zero
    rw [hdw] at hh
    simpa [physicalTaylorCoeff] using hh
  have hnon : ∀ m : ℕ, 0 < m → (m:ℂ)+2*(-s) ≠ 0 := by
    intro m _
    simpa only [mul_neg,sub_eq_add_neg] using horizon_out_circle_nonresonant n hs m
  have he := horizon_canonical_eq_analytic_disk d W hW hdw (-s) hnon
  have heX := he hX
  have hd : deriv (canonicalHorizon d (-s)) X =
      physicalFrobeniusHorizonState (physicalTaylorCoeff W) (-s) X := by
    apply HasDerivAt.deriv
    apply (physical_frobenius_horizon_system_left hW hW0 (-s) hnon X hX).1.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact (he hY).trans (by rw [hdw])
  refine ⟨?_,?_⟩
  · rw [heX,hdw]
    unfold physicalFrobeniusHorizon
    rw [←mul_assoc,←Complex.exp_add,show s*(X:ℂ)+(-s)*(X:ℂ) = 0 by ring,
      Complex.exp_zero,one_mul,out_euler_zero]
    have hz : ‖-Complex.exp (X:ℂ)‖ = Real.exp X := by simp [Complex.norm_exp]
    have hm := horizon_out_coefficient_mass_mono hW (Real.exp_pos X).le
      (show Real.exp X ≤ Real.exp X+2*r by linarith) hbuffer
    apply (horizon_out_circle_series_error hW hW0 n hs (by rw [hz]; exact Real.exp_lt_one_iff.mpr hX)
      (by rw [hz]; exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hlarge)).trans
    rw [hz]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (norm_nonneg s)
  · rw [hd]
    exact horizon_out_series_state_bound hW hW0 X hX n hs hr hbuffer hlarge1 hlarge

end RWZ
