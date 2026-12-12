import RWZ.HorizonLowerPropagationState

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_lower_recessive_value_bound (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hlarge : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    ‖canonicalHorizon d s X‖ ≤ 2*Real.exp (s.re*X) := by
  have he : canonicalHorizon d s X = Complex.exp (s*(X:ℂ))*horizonLeftINEnvelope d s X := by
    unfold horizonLeftINEnvelope
    rw [←mul_assoc,←Complex.exp_add]
    simp
  rw [he,norm_mul,Complex.norm_exp]
  have hre : (s*(X:ℂ)).re = s.re*X := by simp [Complex.mul_re]
  rw [hre]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (horizon_left_in_envelope_norm d hVi hs hlarge X).2 (Real.exp_pos (s.re*X)).le

theorem horizon_lower_geometry (X Y A : ℝ) (hA : A < 0) :
    |min X Y-A|-A+max X Y ≤ max |X-Y| (X+Y)-2*A := by
  have hd : max X Y-min X Y = |X-Y| := by
    rcases le_total X Y with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  have hsum : min X Y+max X Y = X+Y := by
    rcases le_total X Y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; ring
  by_cases hm : min X Y ≤ A
  · rw [abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith [le_max_left |X-Y| (X+Y)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hm))]
    linarith [le_max_right |X-Y| (X+Y)]

/-- Actual lower left direct kernel estimate at every real source/observer.
The proof consumes the actual propagated state; no inverse incidence,
matching formula or growing-solution estimate is supplied as a premise. -/
theorem horizon_lower_left_direct_kernel_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hre : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass d.V ≤ ‖s‖) (X Y : ℝ) :
    ‖horizonDirectSplit d (-s) X Y‖ ≤ (horizonLowerStateBound d W A/‖s‖)*
      Real.exp (s.re*(max |X-Y| (X+Y)-2*A)) := by
  have hR : 0 < ‖s‖ := by rw [hs]; positivity
  have hK : 0 ≤ horizonLowerStateBound d W A := (by linarith [horizon_lower_state_bound_ge_two d W hA])
  have hu := horizon_lower_out_value_global d W hW hdw hVi A hA n hs hre.le hlarge (min X Y)
  have hv := horizon_lower_recessive_value_bound d hVi hre hQlarge (max X Y)
  unfold horizonDirectSplit
  rw [neg_neg,norm_div,norm_mul]
  have hd : ‖(-2:ℂ)*(-s)‖ = 2*‖s‖ := by simp [norm_mul]
  rw [hd]
  calc
    _ ≤ ((horizonLowerStateBound d W A*Real.exp (s.re*(|min X Y-A|-A)))*
        (2*Real.exp (s.re*max X Y)))/(2*‖s‖) :=
      div_le_div_of_nonneg_right (mul_le_mul hu hv (norm_nonneg _) (by positivity)) (by positivity)
    _ = (horizonLowerStateBound d W A/‖s‖)*
        Real.exp (s.re*(|min X Y-A|-A+max X Y)) := by
      rw [show ((horizonLowerStateBound d W A*Real.exp (s.re*(|min X Y-A|-A)))*
        (2*Real.exp (s.re*max X Y)))/(2*‖s‖) =
        (horizonLowerStateBound d W A/‖s‖)*
          (Real.exp (s.re*(|min X Y-A|-A))*Real.exp (s.re*max X Y)) by field_simp; ring,
        ←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (horizon_lower_geometry X Y A hA) hre.le)) (div_nonneg hK hR.le)

end RWZ
