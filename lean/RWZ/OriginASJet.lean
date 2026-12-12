import RWZ.PhysicalOriginOrbitRankOne

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originASGamma (L : ℝ) : ℂ := (L:ℂ)*((L:ℂ)-2)/6

theorem origin_as_coefficient_derivative (L : ℝ) (ν : ℂ) :
    HasDerivAt (physicalOriginMonodromyCoefficient L) ((π:ℂ)*I*ν) ν := by
  have hd := (((hasDerivAt_id ν).pow 2).sub_const (((L:ℂ)*((L:ℂ)-2)/6)^2)).const_mul ((π:ℂ)*I/2)
  convert hd using 1
  dsimp [physicalOriginMonodromyCoefficient]
  ring

theorem origin_as_coefficient_zero (L : ℝ) : physicalOriginMonodromyCoefficient L (originASGamma L) = 0 := by
  unfold physicalOriginMonodromyCoefficient originASGamma
  ring

theorem origin_as_gamma_positive (ell : ℕ) (hell : 2 ≤ ell) :
    0 < (originASGamma (multipoleL ell)).re := by
  have hL := multipole_L_bound ell hell
  have he : originASGamma (multipoleL ell) = ((multipoleL ell*(multipoleL ell-2)/6:ℝ):ℂ) := by
    simp only [originASGamma,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
  rw [he,Complex.ofReal_re]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

/-- Actual regular physical value and ordinary D_X state are frequency
analytic on a common fixed radial disk at the algebraically special point. -/
theorem origin_as_regular_rows_analytic (first : Bool) (L : ℝ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0) :
    AnalyticAt ℂ (fun ν => if first then (physicalOriginOrbitRegularState L ν w0 0).2
      else (physicalOriginOrbitRegularState L ν w0 0).1) (originASGamma L) := by
  have hc := physical_origin_frequency_radius_small L (originASGamma L) (Complex.exp w0) 0 hw.le
  have hF := physical_origin_frequency_regular L (originASGamma L) (Complex.exp w0) 0 (by norm_num)
    (by linarith) (originASGamma L) (by simp)
  have hX := physical_origin_frequency_xstate L (originASGamma L) (Complex.exp w0) 0 (by norm_num)
    (by linarith) (Complex.exp_ne_zero w0) (originASGamma L) (by simp)
  cases first
  · simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitArgument,Complex.ofReal_zero,
      mul_zero,add_zero,physicalOriginRegularLift] using hF
  · simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitArgument,Complex.ofReal_zero,
      mul_zero,add_zero,physicalOriginRegularLiftXState] using hX

/-- BOTH actual ordinary-state rows of the independently constructed
physical circuit have this exact AS frequency derivative. The input v is
FIXED while frequency varies. No derivative estimate is supplied. -/
theorem origin_as_actual_circuit_derivative (first : Bool) (L : ℝ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0) (v : RadialState) :
    HasDerivAt (fun ν => if first then (physicalOriginOrbitPropagator L ν w0 (2*π) v).2
      else (physicalOriginOrbitPropagator L ν w0 (2*π) v).1)
      ((((π:ℂ)*I*originASGamma L)*
        (wronskian (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1
          (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2 v.1 v.2/4))*
        (if first then (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2
          else (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1)) (originASGamma L) := by
  have hF := (origin_as_regular_rows_analytic false L w0 hw).differentiableAt.hasDerivAt
  have hX := (origin_as_regular_rows_analytic true L w0 hw).differentiableAt.hasDerivAt
  have hpair := ((hF.mul_const v.2).sub (hX.const_mul v.1)).div_const 4
  have hcoef := (origin_as_coefficient_derivative L (originASGamma L)).mul hpair
  have hrow := (origin_as_regular_rows_analytic first L w0 hw).differentiableAt.hasDerivAt
  have hd := (hcoef.mul hrow).const_add (if first then v.2 else v.1)
  have he : (fun ν => if first then (physicalOriginOrbitPropagator L ν w0 (2*π) v).2
      else (physicalOriginOrbitPropagator L ν w0 (2*π) v).1) =ᶠ[𝓝 (originASGamma L)]
      (fun ν => (if first then v.2 else v.1)+
        (physicalOriginMonodromyCoefficient L ν*
          (((physicalOriginOrbitRegularState L ν w0 0).1*v.2-
            v.1*(physicalOriginOrbitRegularState L ν w0 0).2)/4))*
          (if first then (physicalOriginOrbitRegularState L ν w0 0).2
            else (physicalOriginOrbitRegularState L ν w0 0).1)) := by
    filter_upwards [ball_mem_nhds (originASGamma L) (by norm_num : (0:ℝ)<1)] with ν hν
    rw [physical_origin_orbit_rank_one L (originASGamma L) ν w0 0 (by norm_num)
      (by simpa using ball_subset_closedBall hν) hw v]
    cases first <;> rfl
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  simp only [origin_as_coefficient_zero,zero_mul,mul_zero,zero_add,add_zero]
  cases first <;> rfl

end RWZ
